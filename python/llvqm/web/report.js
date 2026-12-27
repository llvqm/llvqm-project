"use strict";
(() => {
  const get = id => document.getElementById(id);
  const data = JSON.parse(get("build-data").textContent);
  const input = data.input || {name: "", blocks: [], locations: [], qubits: 0};
  const byLabel = new Map(input.blocks.map((b, i) => [b.id ?? i,
    b.id == null ? b : {...b, ops:b.ops.map(op => ({...op, name:op.name ?? op.op,
      wires:op.wires ?? (op.wire == null ? [] : [op.wire])}))}]));
  const branch = e => (e.cond ?? "r"+e.slot) + " = " + Number(e.bit) + " → B" + e.next;
  const names = {kingston: "IBM Kingston", forte: "IonQ Forte", h2: "Quantinuum H2-1"};
  const sites = new Map(input.locations.map(p => [p.block + "/" + p.instruction, p]));
  const marked = Array.from(document.querySelectorAll("[data-ja]"), el => [el, el.textContent]);
  const filename = input.name.split(/[\\/]/).pop();
  let japanese = navigator.language.startsWith("ja");
  let device = data.targets[0], pathIndex = 0, step = null;
  const chosen = new Map();
  const tr = (en, ja) => japanese ? ja : en;
  const locate = (i, j) => sites.get(i + "/" + j) || {block: i, instruction: j};
  const loc = p => p.line ? (p.candidate ? tr("Candidate ", "候補 ") : "") +
    tr("Line " + p.line, p.line + "行目") : "B" + p.block + " · #" + p.instruction;
  const time = ns => ns >= 1e9 ? (ns/1e9).toFixed(2) + " s" : (ns/1e6).toFixed(1) + " ms";
  const tone = s => s === 0 ? "ok" : s === 1 ? "bad" : "unknown";
  const verdict = item => {
    if (!item) return tr("Not run", "未実行");
    if (item.status === 0) return tr("Checked", "合格");
    if (item.status === 3) return tr("Unverified", "未確認");
    return item.verdict === "violation" ? tr("Violation", "制約違反") : tr("Failed", "失敗");
  };
  const el = (tag, cls = "", ...children) => {
    const node = document.createElement(tag);
    if (cls) node.className = cls;
    for (const child of children) if (child != null) node.append(child);
    return node;
  };
  const box = (cls, ...nodes) => el("div", cls, ...nodes);
  const span = (value, cls = "") => el("span", cls, String(value));
  const code = value => el("code", "", String(value));
  const muted = value => el("small", "muted", value);
  const keyval = (k, v) => box("keyval", span(k), v instanceof Element ? v : code(v));
  const details = (title, ...nodes) => el("details", "", el("summary", "", title), ...nodes);
  const metric = (label, value) => box("stat", muted(label), el("strong", "", String(value)));
  const btn = (label, cls, action, pressed) => {
    const b = el("button", cls, label);
    b.type = "button";
    if (pressed !== undefined) b.setAttribute("aria-pressed", String(pressed));
    b.addEventListener("click", action);
    return b;
  };
  const focus = node => {
    node.focus({preventScroll: true});
    node.scrollIntoView({block: "nearest", inline: "nearest"});
  };
  const pick = (p, move = true) => {
    step = p;
    renderSource();
    if (move) focus(get("source"));
  };
  const link = p => btn(loc(p), "line-link", () => pick(p));
  const flag = value => value ? tr("Yes", "はい") : tr("No", "いいえ");
  const values = {
    "two-qubit": "最悪経路の2量子ビットゲート数", depth: "深さ", total: "2量子ビットゲート総数",
    "optional phase wire for cost comparison": "コスト比較のために補助量子ビットを使用",
    "data-only phase": "データ量子ビットだけで補正",
    "standalone measured output with global phase witness": "単独実行の終端測定用に全体位相を記録",
    "determinant excludes a data-only phase correction": "行列式の制約により補助量子ビットが必要",
    checked: "合格", pending: "未実行", error: "エラー", violation: "制約違反", unverified: "未確認",
    ancillas: "補助量子ビット数", path_two_qubit_max: "最悪経路の2量子ビットゲート数",
    path_depth_bound: "深さ上限", two_qubit: "2量子ビットゲート総数", id: "候補番号",
    radian: "ラジアン", turn: "回転", branch: "分岐", jump: "ジャンプ", return: "出力", reset: "リセット"
  };
  const valueLabel = key => japanese && Object.hasOwn(values, key) ? values[key] : key;
  const reason = (candidate, search) => {
    const text = candidate.reason;
    if (!japanese) return text;
    if (text.startsWith("Best checked candidate under "))
      return "合格した候補を " + search.order.map(valueLabel).join(" → ") + " の順に比較して採用しました。";
    if (text === "Equal objective, later proposal") return "評価値が同じため、先に提案された候補を採用しました。";
    const match = /^(\w+) (\d+) exceeds selected (\d+)$/.exec(text);
    return match ? valueLabel(match[1]) + "が " + match[2] + " で、採用候補の " + match[3] + " を上回ります。" : text;
  };
  const rewriteReason = ({rule, zero, reason}) => {
    if (!japanese) return reason;
    if (rule.startsWith("fold-")) return zero ?
      "位相を含めて厳密に恒等演算となるゲートを除去しました。" :
      "同じ量子ビットに作用するゲートを厳密に一つにまとめました。";
    if (rule === "merge-rz") return zero ?
      "回転角が厳密にゼロの Z 回転を除去しました。" :
      "同じ量子ビットの隣り合う Z 回転の角度を厳密に加算しました。";
    if (reason === "Adjacent inverse gates cancel.") return "隣り合う逆ゲートの対を相殺しました。";
    // A rule without its own sentence. This one holds for every recorded rewrite.
    return "登録済みの規則で回路を厳密に書き換えました。";
  };
  const diagnostic = issue => {
    const exact = sites.get(issue.block + "/" + issue.instruction);
    const point = issue.line ? (exact?.line === issue.line ? exact :
      input.locations.find(p => p.line === issue.line && p.file === input.name)) : null;
    const p = point || (issue.block != null ? {block: issue.block, instruction: issue.instruction} : null);
    const limit = /requires at least (\d+) native correction gates \(limit (\d+)\)/.exec(issue.message);
    const requirements = (issue.message + " " + issue.suggestion).match(/python\/requirements(?:-h2)?\.txt/);
    const install = requirements ? requirements[0] + " の依存パッケージをインストールしてください。" : null;
    const translations = {
      "conditional-op": ["条件分岐内の測定またはリセットに制約があります。", "分岐内での操作に対応する H2 を試してください。"],
      "branch": ["この機種では条件分岐を使えません。", "H2 を試すか、測定結果による分岐を見直してください。"],
      "nested": ["分岐の入れ子に対応していません。", "条件を簡略化するか、H2 を試してください。"],
      "repeat": ["同じ量子ビットを繰り返し測定できません。", "終端で各量子ビットを一度だけ測定するか、H2 を試してください。"],
      "mid-measure": ["終端以外の測定には対応していません。", "動作を保てる場合は末尾で測定するか、H2 を試してください。"],
      direction: ["接続の向きが逆です。", "配置または機種を変更してください。"],
      disconnected: ["この配置では交換経路が見つかりません。", "配置または機種を変更してください。"],
      adapter: [issue.message.includes("No module named 'openqasm3'") ?
        "Kingston の検証に必要な openqasm3 を読み込めません。" : "検証用のアダプターを読み込めません。",
        install || "検証に必要なパッケージを確認してください。"],
      tool: issue.message.includes("Lean") ?
        ["Lean を起動できません。", "指定の Lean をインストールするか、.llqir を使用してください。"] :
        ["LLVM ツールを起動できません。", "LLVM_BIN に必要なツールのあるディレクトリを指定してください。--jit には lli も必要です。"],
      "simulation-limit": ["ローカルシミュレーションの上限を超えました。", "--max-qubits と実行環境の上限を確認するか、シミュレーションを省いてください。"],
      simulation: ["シミュレーションに失敗しました。", "乱数列、量子ビット数、パラメータ、LLVM 環境を確認してください。"],
      "projective-scope": ["射影モードは公開する終端測定を含む単一の静的ブロックでのみ使用できます。", "制御フローやリセットを使う回路、再利用する回路には厳密モードを指定してください。"],
      "phase-capacity": ["位相補正用の配線が不足しています。", "ゼロに初期化した量子ビットを1個確保するか、より大きな機種を選んでください。"],
      "phase-limit": [limit ?
        "位相補正には少なくとも " + limit[1] + " ゲートが必要です（上限 " + limit[2] + "）。" :
        "位相補正に必要なゲート数が上限を超えました。", "位相補正のコストを減らすか、別の機種を試してください。"],
      "phase-placement": ["位相補正に必要な接続経路がありません。", "配置または機種を変更してください。"],
      request: ["Forte には1個以上の物理量子ビットが必要です。", "量子ビットを1個以上指定するか、ローカルで実行してください。"],
      "phase-unverified": ["位相補正を厳密に合成できるか確認できません。", "対応する位相または別の機種を試してください。"],
      capacity: ["量子ビット数が機種の上限を超えています。", "回路の幅を減らすか、より大きな機種を選んでください。"],
      bindings: ["パラメータの指定を確認できません。", "各パラメータに --bind NAME=ANGLE で値を指定してください。"],
      proof: ["変換に必要な証明を確認できません。", "対応する Lean カーネルを再ビルドし、証明監査を実行してください。"],
      candidates: ["検査に合格した候補がありません。", "各候補の診断をレポートまたは JSON で確認してください。"],
      input: ["入力を処理できません。", "ファイルの場所、形式、内容と読み取り権限を確認してください。"],
      output: ["出力を保存できません。", "保存先と書き込み権限を確認してください。"],
      optimization: ["最適化を完了できません。", "命令列と変換履歴を確認してください。"],
      readback: ["機種別ファイルの照合を完了できません。", install || "読み戻した値、ツールとアダプターのバージョンを確認してください。"],
      device: ["機種の検査を完了できません。", "機種情報、アダプターと実行環境を確認してください。"],
      native: ["機種別命令への変換を完了できません。", "回路、パラメータと機種の制約を確認してください。"],
      report: ["レポートを生成できません。", "保存先と測定経路の指定を確認してください。"]
    };
    const ja = japanese && Object.hasOwn(translations, issue.code) ? translations[issue.code] : null;
    const places = issue.locations?.length ? issue.locations : p ? [p] : [];
    return box("issue", box("line", code(issue.code), ...places.map(site =>
      site.block != null || p ? link({...p, ...site}) : code(loc(site)))),
      el("strong", "", ja ? ja[0] : issue.message), el("p", "", ja ? ja[1] : issue.suggestion),
      ja ? details("診断の原文", el("p", "", issue.message), el("p", "", issue.suggestion)) : null);
  };

  function summary() {
    const source = filename || tr("Input unavailable", "入力を読み込めません");
    document.title = source + " · LLVQM";
    const passed = data.files.length;
    const mixed = passed > 0 && passed < data.targets.length;
    const headline = mixed ? tr("Partial success", "一部成功") : verdict(data);
    const intro = box("intro",
      box("", span(tr("OFFLINE BUILD", "オフラインビルド"), "eyebrow"), el("h1", "", source)),
      box("decision " + (mixed ? "partial" : tone(data.status)),
          el("strong", "", headline), span(tr("Exit ", "終了コード ") + data.status),
          span(data.files.length + " / " + data.targets.length + tr(" devices checked", " 機種合格"))));
    const n = input.qubits;
    if (data.input) intro.firstChild.append(box("line meta",
      span(n + tr(n === 1 ? " qubit" : " qubits", " 量子ビット")),
      span(input.blocks.length + tr(input.blocks.length === 1 ? " block" : " blocks", " ブロック")),
      code(input.hash.slice(0, 12)), ...data.bindings.map(pair => code(pair.join(" = ")))));
    if (input.family) {
      // verify-build does not run the Lean source again, so this status is
      // what the build recorded. Do not style it like a completed check.
      const recorded = input.family.status === "reference-checked";
      const kind = input.family.entry === "coherent" ? tr("Coherent", "コヒーレント") : tr("Measured", "測定付き");
      const label = recorded ? tr("Recorded at build: family matches reference graph", "ビルド時の記録: 回路族は参照グラフと一致") :
        tr("Unproved family · no reference graph", "回路族は未証明 · 参照グラフなし");
      intro.firstChild.append(box("line meta", span(kind), span(label, "pill " + (recorded ? "" : "unknown"))));
    }
    const notes = data.diagnostics.filter(d => !d.device).map(item => {
      const status = item.severity === "unverified" ? 3 : 1;
      const stage = item.code.startsWith("simulation") ? tr("Simulation", "シミュレーション") :
        tr("Build", "ビルド");
      return box("build-issue", span(stage + " · " + verdict({status}), "pill " + tone(status)),
                 diagnostic(item));
    });
    get("summary").replaceChildren(intro, ...notes);
  }

  function targets() {
    const buttons = data.targets.map(key => {
      const item = data.devices[key];
      const b = btn(box("target-top", el("strong", "", names[key]),
        span(verdict(item), "pill " + tone(item?.status))), "target", () => {
          device = key;
          for (const peer of get("targets").children)
            peer.setAttribute("aria-pressed", String(peer === b));
          renderDevice();
          get("announce").textContent = names[key] + " " + verdict(item);
        }, key === device);
      b.dataset.device = key;
      b.append(muted(item?.artifact?.file || item?.backend || "—"));
      return b;
    });
    get("targets").replaceChildren(...buttons);
    renderDevice();
  }

  function renderDevice() {
    const item = data.devices[device], host = get("device");
    if (!item) {
      host.replaceChildren(box("pad", verdict(null)));
      return;
    }
    const {artifact: file, search} = item;
    const left = box("pad findings", el("h3", "", tr("Device decision", "機種の判定")));
    if (file) {
      left.append(box("saved", span("✓"), el("strong", "mono", file.file),
                      muted(file.size.toLocaleString() + " B")));
      left.append(keyval(tr("SHA-256", "SHA-256"), file.sha256));
      const entries = [
        keyval(tr("Readback", "読み戻し"), file.readbackHash),
        keyval(tr("Exact target", "変換結果"), file.targetHash),
        keyval(tr("Rounded angles", "角度照合数"), file.roundingSummary.count),
        keyval(tr("Nonzero error bounds", "誤差上限が非ゼロの件数"), file.roundingSummary.nonzero),
        ...Object.entries(file.roundingSummary.maxAbsoluteErrorUpperBound).map(([unit, value]) =>
          keyval(tr("Maximum absolute error bound", "絶対誤差上限の最大値"), value + " " + valueLabel(unit))),
        keyval(tr("Directory", "保存先"), data.directory)];
      if (file.roundingSummary.count) entries.push(muted(tr(
        "The build JSON contains the full rounding record for each angle.",
        "角度ごとの丸めの明細はビルド JSON に保存されています。")));
      left.append(details(tr("File checks and rounding", "ファイル照合と丸め"), ...entries));
    }
    for (const d of item.diagnostics) left.append(diagnostic(d));
    if (item.revision) left.append(details(tr("Profile and proof scope", "機種情報と証明の範囲"),
      keyval(tr("Revision", "リビジョン"), item.revision), keyval("SHA-256", item.profileHash),
      ...item.sources.map(url => el("p", "mono", url)),
      keyval(tr("Requested global phase", "指定した位相モード"), data.globalPhase || "exact"),
      el("p", "", data.globalPhase === "projective" ?
        tr("Lean compares whole operators up to the recorded scalar for standalone terminal readout. Restore and verify it before coherent reuse.",
           "単独実行での終端測定に限り、記録した位相因子を含めて回路全体の作用を Lean で照合します。コヒーレントな再利用には位相の復元と検証が必要です。") :
        tr("Lean preserves exact operators between observations.", "Lean で各観測区間の作用素の厳密な一致を確認します。")),
      el("p", "", tr("File decoding, numerical rounding and hardware behavior are outside the device IR theorem.",
                        "証明は機種別の中間表現までです。読み戻し、数値の丸め、実機の挙動は別に扱います。"))));
    if (!search?.candidates?.length) {
      host.replaceChildren(left);
      return;
    }
    const right = box("pad inspect");
    const selector = el("select");
    selector.id = "candidate";
    for (const c of search.candidates) {
      const saved = c.id === search.selected ? tr(" · selected", " · 採用") : "";
      const option = el("option", "", "#" + c.id + saved + " · " + verdict(c));
      option.value = c.id;
      selector.append(option);
    }
    selector.value = chosen.get(device) ?? search.selected ?? 0;
    const caption = el("label", "", tr("Candidate", "変換候補"));
    caption.htmlFor = selector.id;
    const body = box("candidate-body");
    const change = () => {
      const c = search.candidates.find(row => row.id === Number(selector.value));
      chosen.set(device, c.id);
      const checks = box("checks");
      for (const [key, name] of [["proof", tr("Proof", "証明")], ["constraints", tr("Constraints", "制約")],
                                 ["readback", tr("Readback", "読み戻し")]]) {
        const value = c.checks[key];
        const state = value === "checked" ? 0 : value === "violation" || value === "error" ? 1 : 3;
        const mark = state === 0 ? "✓ " : state === 1 ? "× " : "– ";
        const badge = span(mark + name, "check " + tone(state));
        badge.title = name + " · " + valueLabel(value);
        badge.setAttribute("aria-label", badge.title);
        checks.append(badge);
      }
      const score = c.metrics ? box("stats small-stats",
        metric(tr("Worst-path 2Q", "2量子ビットゲート数（最大）"), c.metrics.path_two_qubit_max),
        metric(tr("Depth bound", "深さ上限"), c.metrics.path_depth_bound),
        c.metrics.pulses === undefined ? null : metric(tr("1Q pulses", "1量子ビットパルス数"), c.metrics.pulses),
        metric(tr("Phase ancillas", "位相補助"), c.ancillas)) : null;
      const plan = details(tr("Placement and reasoning", "配置と選定理由"),
        c.diagnostic ? null : el("p", "", reason(c, search)),
        keyval(tr("Objective", "目的"), valueLabel(search.objective)),
        keyval(tr("Initial placement", "初期配置"), "[" + c.plan.placement.join(", ") + "]"),
        keyval(tr("Passes", "最適化"), c.plan.passes.join(" → ") || "—"),
        keyval(tr("Template", "分解方式"), c.plan.alternate ? tr("alternate", "代替") : tr("standard", "標準")),
        keyval(tr("Retain swaps", "交換後の配置を保持"), flag(c.plan.retain)),
        keyval(tr("Reversed path", "逆向き経路"), flag(c.plan.reverse)),
        c.allocation ? keyval(tr("Phase", "位相"), valueLabel(c.allocation.reason)) : null,
        c.theorem ? keyval(tr("Theorem", "定理"), c.theorem) : null,
        c.evidence ? keyval(tr("Evidence", "照合記録"), c.evidence.sha256) : null);
      body.replaceChildren(checks);
      if (score) body.append(score);
      const cost = search.cost, estimate = cost?.scores[c.id];
      if (estimate) {
        body.append(keyval(tr("Estimated cost", "推定コスト"), estimate.estimatedCost),
          keyval(tr("Priority", "選定基準"), cost.priority === "estimated" ?
            tr("Estimated cost", "推定コスト") : tr("Structural objective", "構造指標")),
          keyval(tr("Structural rank → estimated rank", "構造順位 → 推定順位"),
            (1 + cost.structuralOrder.indexOf(c.id)) + " → " + (1 + cost.estimatedOrder.indexOf(c.id))),
          muted(tr("Unobserved branch arms · ", "未観測の分岐先数 · ") + cost.unobserved.length));
      }
      if (c.equivalence) {
        const eq = c.equivalence;
        body.append(keyval(tr("Global phase · requested → effective", "位相モード・指定 → 適用"),
          eq.requested + " → " + eq.effective));
        body.append(keyval(tr("Proof scope", "証明範囲"), eq.scope));
        body.append(keyval(tr("Residual scalar", "残る位相因子"),
          c.residualScalar ?? ("ζ₈^" + eq.residual.zeta8Exponent + " exp(i·(" + eq.residual.nativeAngle + "))")));
        if (eq.effective === "projective") body.append(el("p", "",
          tr("Standalone terminal readout only. Restore and verify the scalar before coherent reuse.",
             "単独の終端測定専用です。コヒーレントな再利用には位相の復元と検証が必要です。")));
      }
      if (c.phase && c.metrics) {
        const phase = c.phase;
        body.append(keyval(tr("Phase correction", "位相補正"),
          phase.gates + " / " + c.metrics.gates + tr(" gates · ", " ゲート · ") +
          phase.two_qubit + " / " + c.metrics.two_qubit + tr(" two-qubit", " 2量子ビットゲート")));
      }
      if (c.diagnostic) body.append(diagnostic(c.diagnostic));
      body.append(plan);
    };
    selector.addEventListener("change", change);
    const next = btn("→", "next", () => {
      selector.selectedIndex = (selector.selectedIndex+1)%selector.options.length;
      change();
      get("announce").textContent = selector.selectedOptions[0].textContent;
    });
    next.title = tr("Next candidate", "次の候補");
    next.setAttribute("aria-label", next.title);
    next.disabled = selector.options.length < 2;
    const skipped = (search.notTried || []).map(row => muted(
      tr("Not tried (budget): the same plan with one clean spare wire for the phase correction. --budget " +
           row.budget + " includes it.",
         "未試行（探索数の上限）: 同じ計画で、位相補正に予備の量子ビットを1個使う候補があります。--budget " +
           row.budget + " にすると試します。")));
    right.append(box("row", caption, box("picker", selector, next)),
      muted(search.eligible + " / " + search.tried + tr(" eligible · seed ", " 件合格 · シード ") + search.seed),
      ...skipped, body);
    change();
    host.replaceChildren(box("split", left, right));
  }


  let block = input.entry ?? Math.max(0, input.blocks.length-1), trigger;
  function diagram(path, measured) {
    const blocks = path ? path.result.path : [block];
    const ops = [];
    let total = 0;
    for (const i of blocks) {
      const chunk = byLabel.get(i);
      for (let j = 0; j < chunk.ops.length && ops.length < 80; j++) {
        ops.push({op: chunk.ops[j], i, j});
      }
      total += chunk.ops.length;
    }
    const all = new Set(ops.flatMap(row => row.op.wires));
    const wires = input.qubits <= 24 ? Array.from({length: input.qubits}, (_, i) => i)
                                     : [...all].sort((a,b) => a-b).slice(0, 24);
    const namesByWire = new Map();
    for (const p of input.locations) {
      if (!p.wireName) continue;
      const wire = byLabel.get(p.block)?.ops[p.instruction]?.wires[0];
      if (namesByWire.has(wire) && namesByWire.get(wire) !== p.wireName) namesByWire.set(wire, null);
      else namesByWire.set(wire, p.wireName);
    }
    const svg = (tag, attrs, text) => {
      const n = document.createElementNS("http://www.w3.org/2000/svg", tag);
      for (const [name, value] of Object.entries(attrs)) n.setAttribute(name, String(value));
      if (text != null) n.textContent = text;
      return n;
    };
    const hasClassical = input.entry != null && ops.some(({op}) => !op.wires.length);
    const width = Math.max(300, 92+ops.length*52), height = 30+Math.max(wires.length+Number(hasClassical),1)*40;
    const canvas = svg("svg", {width, height, viewBox: "0 0 " + width + " " + height,
      role: "group", "aria-label": tr("Logical circuit", "論理回路")});
    const y = w => 34+40*wires.indexOf(w);
    const classical = 34+40*wires.length;
    if (hasClassical) canvas.append(svg("text", {x:48, y:classical+4, "text-anchor":"end", class:"wire-name"},
                                        tr("bits", "古典")));
    for (const q of wires) {
      const label = namesByWire.get(q);
      canvas.append(svg("text", {x: 48, y: y(q)+4, "text-anchor": "end", class: "wire-name"},
                        (label && label.length <= 2 ? label+" " : "")+"q"+q),
                    svg("line", {x1: 58, x2: width-12, y1: y(q), y2: y(q), class: "wire"}));
    }
    const clipped = ops.length !== total || wires.length < input.qubits;
    const zone = box("svg-zone", canvas);
    ops.forEach(({op, i, j}, idx) => {
      if (op.wires.some(w => !wires.includes(w))) return;
      const x = 86+idx*52, p = locate(i,j), m = measured.get(i+"/"+j);
      const targets = hasClassical && !op.wires.length ? [classical] : op.wires.map(y);
      const low = targets.length ? Math.min(...targets) : 34;
      const high = targets.length ? Math.max(...targets) : 34;
      const group = svg("g", {role:"button", tabindex:0, class:"operation",
        "aria-label":op.name+" "+op.wires.map(q => "q"+q).join(", ")+
          (op.name === "measure" && m ? tr(" · result ", " · 測定値 ") + Number(m.bit) : "") +
          " · "+loc(p)});
      group.dataset.op = i + "/" + j;
      const activate = () => {trigger = group; pick(p);};
      group.addEventListener("click", activate);
      group.addEventListener("keydown", ev => {
        if (ev.key === "Enter" || ev.key === " ") {ev.preventDefault(); activate();}
      });
      if (targets.length > 1) group.append(svg("line", {x1:x,x2:x,y1:low,y2:high,class:"connector"}));
      const text = op.name === "measure" ? (m ? "M="+Number(m.bit) : "M") :
                   op.name === "reset" ? "|0⟩" : op.name.toUpperCase();
      for (const [k, pos] of (targets.length ? targets : [34]).entries()) {
        if (op.name === "barrier") {
          group.append(svg("path", {d:"M"+x+" "+(pos-17)+"v34",class:"fence"}));
        } else if (op.name.includes("swap") && k >= targets.length-2) {
          group.append(svg("path", {d:"M"+(x-6)+" "+(pos-6)+"l12 12m-12 0l12 -12",class:"connector"}));
        } else if (k < targets.length-1) {
          group.append(svg("circle", {cx:x,cy:pos,r:5,class:"control"}));
        } else {
          const label = targets.length > 1 && op.name.startsWith("c") ? text.replace(/^C+/, "") : text;
          group.append(svg("rect", {x:x-18,y:pos-14,width:36,height:28,rx:6,
                                    class:m ? "gate read" : "gate"}),
                       svg("text", {x,y:pos+4,"text-anchor":"middle",class:m ? "read-label" : "gate-label"},
                           label.length <= 4 ? label : label.slice(0,3)+"…"));
        }
      }
      group.append(svg("rect",{x:x-21,y:low-17,width:42,height:high-low+34,rx:8,class:"hit"}));
      canvas.append(group);
    });
    return box("", zone, clipped ? muted(tr("Preview limited to 24 wires and 80 operations.",
                                          "図には最大24本の配線と80命令を表示します。")) : null);
  }

  function renderSource() {
    const host = get("source");
    const p = step || input.locations[0] || {block, instruction:0};
    const row = byLabel.get(p.block), op = row?.ops[p.instruction];
    const name = op?.name || row?.term?.op || (row?.test >= 0 ? "branch" : row?.test === -2 ? "jump" : "return");
    const title = box("row", el("h3","", tr("Source", "ソース")), code(loc(p)));
    const body = box("source-body", title);
    if (p.file) body.append(el("small", "source-file", p.file.split(/[\\/]/).pop()));
    const origins = sites.get(p.block + "/" + p.instruction)?.origins;
    if (origins?.length) body.append(box("line", ...origins.map(site => link({...p, ...site}))));
    const lines = new Map();
    if (p.line) for (const site of input.locations) {
      if (site.file === p.file && site.text && Math.abs(p.line-site.line) < 6) lines.set(site.line, site.text);
    }
    if (p.text) lines.set(p.line, p.text);
    const excerpt = box("excerpt");
    for (const [line, text] of [...lines].sort(([a],[b]) => a-b)) {
      excerpt.append(box("source-row" + (line === p.line ? " here" : ""), span(line), code(text)));
    }
    if (!lines.size) excerpt.append(el("p","",tr("No unique source line. Showing the IR location.",
                                                 "元の行を特定できないため、IR の位置を表示します。")));
    const point = data.paths[pathIndex]?.events.find(e => e.block === p.block && e.instruction === p.instruction);
    body.append(excerpt, box("line source-point", code("B"+p.block+" · #"+p.instruction),
                             code((op && name !== "reset" ? name : valueLabel(name))+" "+(op ? op.wires.map(q=>"q"+q).join(" ") : ""))));
    if (point && "p1" in point) {
      body.append(el("p", "sample mono", "P(1) "+point.p1+" · u["+point.draws+"] "+point.sample+
                     " → "+Number(point.bit)));
    }
    if (point?.kind === "branch") body.append(el("p", "sample mono", branch(point)));
    const nav = btn(tr("Back to circuit", "回路に戻る"), "source-back", () => {
      const dest = trigger?.isConnected ? trigger : get("trajectory").querySelector("button, [role=button]");
      if (dest) focus(dest);
    });
    host.replaceChildren(body, nav);
    for (const node of document.querySelectorAll("[data-op]"))
      node.setAttribute("aria-pressed", String(node.dataset.op === p.block+"/"+p.instruction));
  }

  function outputLabel(bits) {
    const groups = input.registers;
    if (!bits) return "∅";
    if (!groups?.length || (groups.length === 1 && groups[0].name === "out")) return bits;
    let start = 0;
    const labels = [];
    for (const {name, width} of groups) {
      if (!name || !Number.isSafeInteger(width) || width < 0) return bits;
      labels.push(name + ": " + (bits.slice(start, start + width) || "∅"));
      start += width;
    }
    return start === bits.length ? labels.join(" | ") : bits;
  }

  function renderPath() {
    const path = data.paths[pathIndex], host = get("trajectory");
    const events = path?.events.filter(e => e.kind === "measure" || e.kind === "reset") || [];
    const measured = new Map(events.map(e => [e.block+"/"+e.instruction, e]));
    const head = box("row");
    if (path) {
      const count = events.filter(e => e.kind === "measure").length;
      head.append(el("strong","",count+tr(count === 1 ? " measurement" : " measurements", " 回の測定")),
                  code(path.result.draws+tr(path.result.draws === 1 ? " draw" : " draws", " 回の乱数消費")));
    } else {
      head.append(el("strong","",tr("Static block", "静的ブロック")));
      const select = el("select");
      select.setAttribute("aria-label", tr("Block", "ブロック"));
      for (const i of [...byLabel.keys()].reverse()) {
        const o = el("option", "", "B"+i);
        o.value = i;
        select.append(o);
      }
      select.value = block;
      select.onchange = () => {block = Number(select.value); renderPath(); focus(host.querySelector("select"));};
      head.append(select);
    }
    host.replaceChildren(head, diagram(path, measured));
    const buttons = box("readouts");
    for (const e of events) {
      const p = locate(e.block,e.instruction);
      const label = (e.kind === "reset" ? tr("reset ", "リセット ") : "") + (p.wireName || "q"+e.wire);
      const button = btn(box("", el("strong","mono", label+" = "+Number(e.bit)), muted(loc(p))),
        "readout", () => {trigger = button; pick(p);});
      button.dataset.op = e.block+"/"+e.instruction;
      buttons.append(button);
    }
    if (events.length) host.append(buttons);
    const event = events[0];
    step = event ? locate(event.block,event.instruction) : locate(path?.result.path[0] ?? block, 0);
    if (path) {
      host.append(details(tr("Draws, branches and replay", "乱数列・分岐・再現コマンド"),
        keyval(tr("Samples", "乱数列"), path.samples.join(", ")),
        keyval(tr("Blocks", "ブロック"), path.result.path.map(i => "B"+i).join(" → ")),
        ...path.events.filter(e => e.kind === "branch").map(e =>
          box("line", link(locate(e.block,e.instruction)), code(branch(e)))),
        path.command ? el("pre", "command", path.command) :
          muted(tr("Replay with the saved input IR and samples.", "保存した入力 IR と乱数列で再生できます。"))));
    } else host.append(muted(tr("Use --simulate or add --path-samples to inspect measurements.",
                                 "測定を調べるには --simulate または --path-samples を指定してください。")));
    renderSource();
    get("announce").textContent = path ? tr("Output ", "出力 ") + outputLabel(path.bits) : "B" + block;
  }


  function circuit() {
    get("circuit").hidden = !input.blocks.length;
    if (!input.blocks.length) return;
    const paths = get("paths");
    paths.replaceChildren();
    if (data.paths.length) {
      paths.append(muted(tr("Output", "出力")));
      data.paths.forEach((p, i) => {
        const label = outputLabel(p.bits);
        const button = btn(label, "choice mono", () => {
          pathIndex = i;
          for (const other of paths.querySelectorAll("button"))
            other.setAttribute("aria-pressed", String(other === button));
          renderPath();
        }, pathIndex === i);
        button.setAttribute("aria-label", tr("Path ", "経路 ") + (i+1) + " · " + label);
        button.title = "#" + (i+1) + "  " + p.samples.join(", ");
        paths.append(button);
      });
    }
    renderPath();
    const check = data.comparison;
    const messages = get("execution");
    messages.replaceChildren();
    if (check) {
      const tools = check.jit ? "Lean + LLVM ORC" : "Lean";
      messages.append(box("line", span(tools, "mono"),
        span(check.stages + tr(" stages", " 段階")),
        span(check.matches ? tr("Matched on the build sample", "ビルド時の経路で一致") :
                             tr("Different result", "不一致"), "pill " + (check.matches ? "ok" : "bad"))));
      if (check.first) {
        const f = check.first;
        const mismatch = box("issue", el("strong", "", f.stage + " · " + f.comparison),
          el("p","", f.fields.join(", ")), el("p", "", f.explanation));
        if (f.expected?.source) mismatch.append(link(f.expected.source));
        mismatch.append(details(tr("Observation details","観測内容"), el("pre", "raw", JSON.stringify(f,null,2))));
        messages.append(mismatch);
      }
    }
    if (data.paths.length) messages.append(muted(tr(
      "Showing local replay only. Changing the path leaves the device decisions above unchanged.",
      "表示はローカル再生の結果です。経路を変えても、上の機種判定には影響しません。")));
  }

  function passHistory(trace) {
    const table = el("table", "pass-history");
    const headings = [tr("Pass", "最適化パス"), tr("Changed blocks", "変更ブロック数"),
                      tr("Edited instructions", "変更範囲の命令数")];
    const title = tr("Pass history", "変換履歴");
    table.setAttribute("aria-label", title);
    table.append(el("thead", "", el("tr", "", ...headings.map(text => el("th", "", text)))));
    const body = el("tbody");
    for (const row of trace) {
      const count = key => row.changes.reduce((sum, change) => sum + change[key].length, 0);
      const name = Array.isArray(row.pass) ? row.pass.join(" → ") : row.pass;
      const edit = row.changes.length ? count("original") + " → " + count("replacement") : "—";
      body.append(el("tr", "", el("th", "mono", name), el("td", "", String(row.changes.length)),
                     el("td", "", edit)));
    }
    table.append(body);
    return details(title, table);
  }

  function analysis() {
    const perf = data.performance, opt = data.optimization;
    const host = get("performance");
    host.replaceChildren();
    get("analysis").hidden = !perf && !opt;
    const stats = box("stats");
    const needsPsutil = /\bpsutil\b/i.test(perf?.memory?.unavailable);
    if (opt) {
      const delta = key => {
        const x = opt.before[key], y = opt.after[key];
        return x === y ? String(x) : x+" → "+y;
      };
      stats.append(metric(tr("Logical gates","論理ゲート数"), delta("gates")),
                   input.entry == null ?
                     metric(tr("Worst-path 2Q","2量子ビットゲート数（最大）"), delta("path_two_qubit_max")) :
                     metric(tr("Worst-path multi-qubit", "多量子ビットゲート数（最大）"), delta("path_multi_qubit_max")),
                   metric(tr("Depth bound","深さ上限"), delta("path_depth_bound")));
    }
    if (perf) {
      const memory = perf.peakRssBytes != null ? (perf.peakRssBytes/1048576).toFixed(1)+" MiB" :
        needsPsutil ? tr("Needs psutil", "psutil が必要") : "—";
      stats.append(metric(tr("Build time","ビルド時間"), time(perf.elapsedNs)),
                   metric(tr("Sampled peak RSS","観測最大 RSS"), memory));
    }
    host.append(stats);
    if (opt) {
      const body = box("analysis");
      body.append(box("line", el("h3","",tr("Rewrite replay", "変換の再検証")),
                      span(opt.replay === "checked" ? tr("Checked", "一致") : opt.replay,
                           "check " + (opt.replay === "checked" ? "ok" : "unknown"))));
      if (!opt.rewrites?.length) body.append(muted(tr("No recorded edits.", "記録された変更はありません。")));
      for (const change of opt.rewrites || []) {
        const row = box("line edit", code(change.rule));
        for (const p of change.originals) row.append(link(locate(p.block,p.instruction)));
        row.append(span(rewriteReason(change)));
        body.append(row);
      }
      body.append(passHistory(opt.trace));
      host.append(body);
    }
    if (perf) {
      const meta = details(tr("Timings and memory", "処理時間とメモリ"),
        muted(tr("Sampled process-tree RSS, including subprocesses. Short peaks can be missed.",
                 "子プロセスを含む RSS の標本値です。短時間のピークは含まれない場合があります。")));
      if (perf.memory.unavailable) {
        const message = needsPsutil ?
          tr("Memory sampling needs psutil.", "メモリの計測には psutil が必要です。") :
          tr("Memory sampling was unavailable.", "メモリを計測できませんでした。");
        meta.append(el("p", "memory-note", message),
          details(tr("Original diagnostic", "診断の原文"), code(perf.memory.unavailable)));
      }
      for (const t of perf.passes) {
        const prefix = t.device ? names[t.device] + " #" + t.candidate : tr("Input","入力");
        meta.append(keyval(prefix + " · " + t.passes.join(" + "), time(t.elapsedNs)));
      }
      host.append(box("analysis", meta));
    }
  }

  function render() {
    document.documentElement.lang = japanese ? "ja" : "en";
    get("language").textContent = tr("日本語", "English");
    get("language").lang = tr("ja","en");
    for (const [node,en] of marked) node.textContent = tr(en, node.dataset.ja);
    summary();
    targets();
    circuit();
    analysis();
  }
  get("language").onclick = () => {japanese = !japanese; render();};
  render();
})();
