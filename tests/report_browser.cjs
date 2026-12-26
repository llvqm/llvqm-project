// Pass either a three-path adaptive report or the folder from browser_reports.py.
const {statSync} = require("node:fs");
const {join} = require("node:path");
const assert = require("node:assert/strict");
const {pathToFileURL} = require("node:url");
const {chromium} = require("playwright-core");

async function exercise(browser, locale, width, file) {
  const page = await browser.newPage({viewport: {width, height: 850}, locale, offline: true});
  const errors = [], remote = [];
  page.on("pageerror", error => errors.push(error.message));
  page.on("console", msg => {if (msg.type() === "error") errors.push(msg.text());});
  page.on("request", request => {if (!request.url().startsWith("file:")) remote.push(request.url());});
  await page.goto(pathToFileURL(file).href);
  const summary = page.locator("#summary");
  assert.match(await summary.innerText(), /1 \/ 3/);
  const text = await summary.innerText();
  assert.match(text, locale.startsWith("ja") ? /一部成功/ : /Partial success/);
  assert.match(text, /(?:Exit|終了コード) 1/);
  assert.deepEqual(await page.locator(".choice").allInnerTexts(), ["000", "100", "111"]);
  assert.deepEqual(await page.locator(".read-label").allTextContents(), ["M=1", "M=1", "M=0"]);
  assert.equal(await page.locator(".target").count(), 3);
  assert.equal(await page.locator(".choice").count(), 3);
  assert.equal(await page.locator(".readout").count(), 3);
  const read = page.locator(".readout");
  assert.match(await read.nth(2).innerText(), /d = 0/);
  const path = page.locator(".choice").filter({hasText: "111"});
  await path.focus();
  await page.keyboard.press("Enter");
  assert.equal(await read.count(), 4);
  assert.equal(await summary.innerText(), text);
  assert.deepEqual(await page.locator(".read-label").allTextContents(), ["M=1", "M=0", "M=1", "M=1"]);
  assert.match(await read.nth(2).innerText(), /c = 1/);
  await read.nth(2).focus();
  await page.keyboard.press("Space");
  assert.equal(await page.evaluate(() => document.activeElement.id), "source");
  assert.match(await page.locator(".here").innerText(), /measure c/);
  await page.keyboard.press("Tab");
  await page.keyboard.press("Enter");
  assert.equal(await read.nth(2).evaluate(el => document.activeElement === el), true);
  await page.locator(".operation").first().focus();
  await page.keyboard.press("Enter");
  assert.match(await page.locator(".here").innerText(), /gate \.h a/);
  await page.locator(".findings .line-link").first().press("Enter");
  assert.match(await page.locator(".here").innerText(), /measure b/);
  await page.locator("[data-device=h2]").press("Enter");
  assert.match(await page.locator(".findings").innerText(), /h2\.bc/);
  await page.locator(".next").focus();
  await page.keyboard.press("Enter");
  assert.equal(await page.locator("#candidate").inputValue(), "1");
  assert.equal(await page.locator(".choice[aria-pressed=true]").innerText(), "111");
  assert.equal(await summary.innerText(), text);
  await page.locator("#language").press("Enter");
  assert.equal(await page.locator("html").getAttribute("lang"), locale.startsWith("ja") ? "en" : "ja");
  assert.match(await summary.innerText(), locale.startsWith("ja") ? /Partial success/ : /一部成功/);
  assert.match(await page.locator(".findings").innerText(), /h2\.bc/);
  assert.equal(await page.locator("#candidate").inputValue(), "1");
  assert.equal(await page.locator(".choice[aria-pressed=true]").innerText(), "111");
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true);
  assert.deepEqual(errors, []);
  assert.deepEqual(remote, []);
  console.log(locale, width, "keyboard, source, verdict, locale and offline checks passed");
  await page.close();
}

async function more(browser, locale, folder) {
  const page = await browser.newPage({viewport:{width:320, height:750}, locale, offline:true});
  const ja = locale.startsWith("ja");
  const problems = [];
  page.on("pageerror", e => problems.push(e.message));
  page.on("console", msg => {if (msg.type() === "error") problems.push(msg.text());});
  page.on("request", req => {if (!req.url().startsWith("file:")) problems.push(req.url());});
  const summary = page.locator("#summary");
  const fits = async () => assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true);
  const load = async (name, label, status) => {
    await page.goto(pathToFileURL(join(folder, name + ".html")).href);
    assert.equal(await page.locator(".decision strong").innerText(), label);
    assert.ok((await summary.innerText()).includes((ja ? "終了コード " : "Exit ") + status));
    await fits();
  };
  await load("grouped", ja ? "合格" : "Checked", 0);
  assert.match(await summary.innerText(), /1 \/ 1/);
  const saved = await summary.innerText(), paths = page.locator(".choice");
  assert.deepEqual(await paths.allInnerTexts(), ["Bell: 11 | XX: 11", "Bell: 01 | XX: 10"]);
  assert.equal(await paths.nth(1).getAttribute("aria-label"), (ja ? "経路 2" : "Path 2") + " · Bell: 01 | XX: 10");
  await paths.first().focus();
  await page.keyboard.press("Tab");
  await page.keyboard.press("Space");
  assert.equal(await paths.nth(1).getAttribute("aria-pressed"), "true");
  assert.deepEqual(await page.locator(".read-label").allTextContents(), ["M=0", "M=1", "M=1", "M=0"]);
  assert.equal(await summary.innerText(), saved);
  assert.match(await page.locator(".findings").innerText(), /forte\.json/);
  await page.locator(".candidate-body details summary").first().click();
  const plan = await page.locator(".candidate-body").innerText();
  if (ja) {
    assert.match(plan, /最悪経路の2量子ビットゲート数/);
    assert.match(plan, /データ量子ビットだけで補正/);
    assert.doesNotMatch(plan, /two-qubit|data-only phase|standard|alternate|true|false|Best checked/);
  }
  await page.locator(".findings details summary").first().click();
  assert.match(await page.locator(".findings").innerText(), ja ? /絶対誤差上限の最大値/ : /Maximum absolute error bound/);
  await page.locator(".analysis details summary").first().click();
  assert.ok(await page.locator(".pass-history tbody tr").count() > 0);
  assert.doesNotMatch(await page.locator(".pass-history").innerText(), /[a-f0-9]{64}/);
  await fits();
  await page.locator("#language").press("Enter");
  assert.equal(await page.locator(".choice[aria-pressed=true]").innerText(), "Bell: 01 | XX: 10");
  await load("identity", ja ? "合格" : "Checked", 0);
  await page.locator(".operation").first().press("Enter");
  assert.match(await page.locator(".source-point").innerText(), /id q0/);
  await load("folded", ja ? "合格" : "Checked", 0);
  await page.locator(".analysis details summary").first().click();
  const edits = await page.locator(".line.edit").evaluateAll(rows => rows.map(row =>
    [row.querySelector("code").innerText, row.querySelector("span").innerText]));
  assert.deepEqual(edits, ja ? [
    ["fold-phase", "同じ量子ビットに作用するゲートを厳密に一つにまとめました。"],
    ["fold-rotations", "位相を含めて厳密に恒等演算となるゲートを除去しました。"],
    ["h", "隣り合う逆ゲートの対を相殺しました。"]] : [
    ["fold-phase", "Adjacent gates on the same wires add their exact angles."],
    ["fold-rotations", "The exact operator is the identity, including its phase."],
    ["h", "Adjacent inverse gates cancel."]]);
  await load("simulation-only-error", ja ? "未確認" : "Unverified", 3);
  assert.match(await summary.innerText(), /1 \/ 1/);
  await load("validator", ja ? "未確認" : "Unverified", 3);
  assert.match(await page.locator(".findings .issue").innerText(), /python\/requirements-h2\.txt/);
  await load("failed", ja ? "失敗" : "Failed", 1);
  assert.match(await summary.innerText(), /0 \/ 1/);
  await load("simulation", ja ? "一部成功" : "Partial success", 1);
  assert.match(await summary.innerText(), /1 \/ 2/);
  assert.match(await page.locator(".build-issue").innerText(), ja ? /シミュレーション/ : /Simulation/);
  await load("unverified", ja ? "未確認" : "Unverified", 3);
  assert.match(await page.locator("#performance .stats").innerText(), ja ? /psutil が必要/ : /Needs psutil/);
  const issue = page.locator(".findings .issue");
  if (ja) {
    assert.match(await issue.innerText(), /openqasm3 を読み込めません/);
    assert.match(await issue.innerText(), /python\/requirements\.txt/);
    assert.doesNotMatch(await issue.innerText(), /No module named/);
    await issue.locator("summary").click();
  }
  assert.match(await issue.innerText(), /No module named 'openqasm3'/);
  await page.locator(".analysis").last().locator("summary").first().click();
  assert.match(await page.locator(".memory-note").innerText(), ja ? /psutil が必要/ : /Memory sampling needs psutil/);
  await fits();
  assert.deepEqual(problems, []);
  console.log(locale, 320, "grouped paths, outcomes, messages, plan, rounding and passes checked");
  await page.close();
}

(async () => {
  const browser = await chromium.launch({executablePath:process.env.CHROME_BIN, headless:true});
  try {
    const arg = process.argv[2], folder = statSync(arg).isDirectory();
    for (const [locale,width] of [["ja-JP",1280],["en-US",375],["ja-JP",320]])
      await exercise(browser, locale, width, folder ? join(arg, "adaptive.html") : arg);
    if (folder) for (const locale of ["en-US","ja-JP"]) await more(browser, locale, arg);
  } finally {
    await browser.close();
  }
})().catch(e => {console.error(e); process.exitCode = 1;});
