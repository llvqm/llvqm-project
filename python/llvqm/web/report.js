"use strict";
(() => {
  const get = id => document.getElementById(id);
  const data = JSON.parse(get("build-data").textContent);
  const input = data.input || {name: "", blocks: [], locations: [], qubits: 0};
  const names = {kingston: "IBM Kingston", forte: "IonQ Forte", h2: "Quantinuum H2-1"};
  const sites = new Map(input.locations.map(p => [p.block + "/" + p.instruction, p]));
  const marked = Array.from(document.querySelectorAll("[data-ja]"), el => [el, el.textContent]);
  const filename = input.name.split(/[\\/]/).pop();
  let japanese = navigator.language.startsWith("ja");
  let device = data.targets[0], pathIndex = 0, step = null;
  const chosen = new Map();
  const tr = (en, ja) => japanese ? ja : en;
  const locate = (i, j) => sites.get(i + "/" + j) || {block: i, instruction: j};
  const loc = p => p.line ? tr("Line " + p.line, p.line + "行目") : "B" + p.block + " · #" + p.instruction;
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
  const diagnostic = issue => {
    const exact = sites.get(issue.block + "/" + issue.instruction);
    const point = issue.line ? (exact?.line === issue.line ? exact :
      input.locations.find(p => p.line === issue.line && p.file === input.name)) : null;
    const p = point || (issue.block != null ? {block: issue.block, instruction: issue.instruction} : null);
    const translations = {
      "conditional-op": ["条件分岐内の測定またはリセットに制約があります。", "分岐内での操作に対応する H2 を試してください。"],
      "branch": ["この機種では条件分岐を使えません。", "H2 を試すか、測定結果による分岐を見直してください。"],
      "nested": ["分岐の入れ子に対応していません。", "条件を簡略化するか、H2 を試してください。"],
      "repeat": ["同じ量子ビットを繰り返し測定できません。", "終端で各量子ビットを一度だけ測定するか、H2 を試してください。"],
      "mid-measure": ["終端以外の測定には対応していません。", "動作を保てる場合は末尾で測定するか、H2 を試してください。"]
    };
    const ja = japanese && Object.hasOwn(translations, issue.code) ? translations[issue.code] : null;
    return box("issue", box("line", code(issue.code), p ? link(p) : null),
      el("strong", "", ja ? ja[0] : issue.message), el("p", "", ja ? ja[1] : issue.suggestion),
      ja ? details("診断の原文", el("p", "", issue.message), el("p", "", issue.suggestion)) : null);
  };

  function summary() {
    const source = filename || tr("Input unavailable", "入力を読み込めません");
    document.title = source + " · LLVQM";
    const intro = box("intro",
      box("", span(tr("OFFLINE BUILD", "オフラインビルド"), "eyebrow"), el("h1", "", source)),
      box("decision " + tone(data.status),
          el("strong", "", verdict(data)), span(tr("Exit ", "終了コード ") + data.status),
          span(data.files.length + " / " + data.targets.length + tr(" devices checked", " 機種合格"))));
    const n = input.qubits;
    if (data.input) intro.firstChild.append(box("line meta",
      span(n + tr(n === 1 ? " qubit" : " qubits", " 量子ビット")),
      span(input.blocks.length + tr(input.blocks.length === 1 ? " block" : " blocks", " ブロック")),
      code(input.hash.slice(0, 12)), ...data.bindings.map(pair => code(pair.join(" = ")))));
    const notes = data.diagnostics.filter(d => !d.device).map(diagnostic);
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
        keyval(tr("Rounded angles", "角度照合数"), file.rounding.length),
        keyval(tr("Directory", "保存先"), data.directory)];
      if (file.rounding.length) entries.push(el("pre", "raw", JSON.stringify(file.rounding, null, 2)));
      left.append(details(tr("File checks and rounding", "ファイル照合と丸め"), ...entries));
    }
    for (const d of item.diagnostics) left.append(diagnostic(d));
    if (item.revision) left.append(details(tr("Profile and proof scope", "機種情報と証明の範囲"),
      keyval(tr("Revision", "リビジョン"), item.revision), keyval("SHA-256", item.profileHash),
      ...item.sources.map(url => el("p", "mono", url)),
      el("p", "", tr("Lean covers the checked transformation to exact device IR under its stated assumptions. File decoding, numerical rounding and hardware behavior are outside that theorem.",
                        "Lean の証明範囲は所定の仮定に基づく機種別の厳密な中間表現までです。読み戻し、数値の丸め、実機の挙動は別に扱います。"))));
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
        badge.title = name + " · " + value;
        badge.setAttribute("aria-label", badge.title);
        checks.append(badge);
      }
      const score = c.metrics ? box("stats small-stats",
        metric(tr("Worst-path 2Q", "2量子ビットゲート数（最大）"), c.metrics.path_two_qubit_max),
        metric(tr("Depth bound", "深さ上限"), c.metrics.path_depth_bound),
        metric(tr("Phase ancillas", "位相補助"), c.ancillas)) : null;
      const plan = details(tr("Placement and reasoning", "配置と選定理由"),
        c.diagnostic ? null : el("p", "", c.reason), keyval(tr("Objective", "目的"), search.objective),
        keyval(tr("Initial placement", "初期配置"), "[" + c.plan.placement.join(", ") + "]"),
        keyval(tr("Passes", "最適化"), c.plan.passes.join(" → ") || "—"),
        keyval(tr("Template", "分解方式"), c.plan.alternate ? "alternate" : "standard"),
        keyval(tr("Retain swaps", "交換後の配置を保持"), c.plan.retain),
        keyval(tr("Reversed path", "逆向き経路"), c.plan.reverse),
        c.allocation ? keyval(tr("Phase", "位相"), c.allocation.reason) : null,
        c.theorem ? keyval(tr("Theorem", "定理"), c.theorem) : null,
        c.evidence ? keyval(tr("Evidence", "照合記録"), c.evidence.sha256) : null);
      body.replaceChildren(checks);
      if (score) body.append(score);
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
    right.append(box("row", caption, box("picker", selector, next)),
      muted(search.eligible + " / " + search.tried + tr(" eligible · seed ", " 件合格 · シード ") + search.seed),
      body);
    change();
    host.replaceChildren(box("split", left, right));
  }


  let block = Math.max(0, input.blocks.length-1), trigger;
  function diagram(path, measured) {
    const blocks = path ? path.result.path : [block];
    const ops = [];
    let total = 0;
    for (const i of blocks) {
      const chunk = input.blocks[i];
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
      const wire = input.blocks[p.block]?.ops[p.instruction]?.wires[0];
      if (namesByWire.has(wire) && namesByWire.get(wire) !== p.wireName) namesByWire.set(wire, null);
      else namesByWire.set(wire, p.wireName);
    }
    const svg = (tag, attrs, text) => {
      const n = document.createElementNS("http://www.w3.org/2000/svg", tag);
      for (const [name, value] of Object.entries(attrs)) n.setAttribute(name, String(value));
      if (text != null) n.textContent = text;
      return n;
    };
    const width = Math.max(300, 92+ops.length*52), height = 30+Math.max(wires.length,1)*40;
    const canvas = svg("svg", {width, height, viewBox: "0 0 " + width + " " + height,
      role: "group", "aria-label": tr("Logical circuit", "論理回路")});
    const y = w => 34+40*wires.indexOf(w);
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
      const targets = op.wires.map(y);
      const low = targets.length ? Math.min(...targets) : 34;
      const high = targets.length ? Math.max(...targets) : 34;
      const group = svg("g", {role:"button", tabindex:0, class:"operation",
        "aria-label":op.name+" "+op.wires.map(q => "q"+q).join(", ")+" · "+loc(p)});
      group.dataset.op = i + "/" + j;
      const activate = () => {trigger = group; pick(p);};
      group.addEventListener("click", activate);
      group.addEventListener("keydown", ev => {
        if (ev.key === "Enter" || ev.key === " ") {ev.preventDefault(); activate();}
      });
      if (targets.length > 1) group.append(svg("line", {x1:x,x2:x,y1:low,y2:high,class:"connector"}));
      const text = op.name === "measure" ? (m ? "M"+Number(m.bit) : "M") :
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
    const row = input.blocks[p.block], op = row?.ops[p.instruction];
    const name = op?.name || (row?.test >= 0 ? "branch" : row?.test === -2 ? "jump" : "return");
    const title = box("row", el("h3","", tr("Source", "ソース")), code(loc(p)));
    const body = box("source-body", title);
    if (p.file) body.append(el("small", "source-file", p.file.split(/[\\/]/).pop()));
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
                             code(name+" "+(op ? op.wires.map(q=>"q"+q).join(" ") : ""))));
    if (point && "p1" in point) {
      body.append(el("p", "sample mono", "P(1) "+point.p1+" · u["+point.draws+"] "+point.sample+
                     " → "+Number(point.bit)));
    }
    if (point?.kind === "branch") body.append(el("p", "sample mono",
      "r"+point.slot+" = "+Number(point.bit)+" → B"+point.next));
    const nav = btn(tr("Back to circuit", "回路に戻る"), "source-back", () => {
      const dest = trigger?.isConnected ? trigger : get("trajectory").querySelector("button, [role=button]");
      if (dest) focus(dest);
    });
    host.replaceChildren(body, nav);
    for (const node of document.querySelectorAll("[data-op]"))
      node.setAttribute("aria-pressed", String(node.dataset.op === p.block+"/"+p.instruction));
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
      for (let i=input.blocks.length-1; i>=0; i--) {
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
      const label = (e.kind === "reset" ? "reset " : "") + (p.wireName || "q"+e.wire);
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
          box("line", link(locate(e.block,e.instruction)), code("r"+e.slot+" = "+Number(e.bit)+" → B"+e.next))),
        path.command ? el("pre", "command", path.command) :
          muted(tr("Replay with the saved input IR and samples.", "保存した入力 IR と乱数列で再生できます。"))));
    } else host.append(muted(tr("Use --simulate or add --path-samples to inspect measurements.",
                                 "測定を調べるには --simulate または --path-samples を指定してください。")));
    renderSource();
    get("announce").textContent = path ? tr("Output ", "出力 ") + path.bits : "B" + block;
  }


  function circuit() {
    get("circuit").hidden = !input.blocks.length;
    if (!input.blocks.length) return;
    const paths = get("paths");
    paths.replaceChildren();
    if (data.paths.length) {
      paths.append(muted(tr("Output", "出力")));
      data.paths.forEach((p, i) => {
        const button = btn(p.bits || "∅", "choice mono", () => {
          pathIndex = i;
          for (const other of paths.querySelectorAll("button"))
            other.setAttribute("aria-pressed", String(other === button));
          renderPath();
        }, pathIndex === i);
        button.setAttribute("aria-label", tr("Path ", "経路 ") + (i+1) + " · " + (p.bits || "∅"));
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

  function analysis() {
    const perf = data.performance, opt = data.optimization;
    const host = get("performance");
    host.replaceChildren();
    get("analysis").hidden = !perf && !opt;
    const stats = box("stats");
    if (opt) {
      const delta = key => {
        const x = opt.before[key], y = opt.after[key];
        return x === y ? String(x) : x+" → "+y;
      };
      stats.append(metric(tr("Logical gates","論理ゲート数"), delta("gates")),
                   metric(tr("Worst-path 2Q","2量子ビットゲート数（最大）"), delta("path_two_qubit_max")),
                   metric(tr("Depth bound","深さ上限"), delta("path_depth_bound")));
    }
    if (perf) {
      const memory = perf.peakRssBytes == null ? "—" : (perf.peakRssBytes/1048576).toFixed(1)+" MiB";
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
        row.append(span(tr(change.reason, change.zero ?
          "回転角が厳密にゼロの Z 回転を除去しました。" : change.rule === "merge-rz" ?
          "同じ量子ビットの隣り合う Z 回転の角度を厳密に加算しました。" :
          "隣り合う逆ゲートの対を相殺しました。")));
        body.append(row);
      }
      body.append(details(tr("Pass history", "変換履歴"), el("pre","raw",JSON.stringify(opt.trace, null, 2))));
      host.append(body);
    }
    if (perf) {
      const meta = details(tr("Timings and memory", "処理時間とメモリ"),
        muted(tr("Sampled process-tree RSS, including subprocesses. Short peaks can be missed.",
                 "子プロセスを含む RSS の標本値です。短時間のピークは含まれない場合があります。")));
      if (perf.memory.unavailable) meta.append(el("p","",perf.memory.unavailable));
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
