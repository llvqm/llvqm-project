// Optional browser acceptance test. Pass the three-path adaptive example from docs/Reports.md.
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
  assert.equal(await page.locator(".target").count(), 3);
  assert.equal(await page.locator(".choice").count(), 3);
  assert.equal(await page.locator(".readout").count(), 3);
  const read = page.locator(".readout");
  assert.match(await read.nth(2).innerText(), /d = 0/);
  const path = page.locator(".choice").filter({hasText: "111"});
  await path.focus();
  await page.keyboard.press("Enter");
  assert.equal(await read.count(), 4);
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
  assert.equal(await page.locator("#candidate").inputValue(), "1");
  assert.equal(await page.locator(".choice[aria-pressed=true]").innerText(), "111");
  assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true);
  assert.deepEqual(errors, []);
  assert.deepEqual(remote, []);
  console.log(locale, width, "keyboard, source, verdict, locale and offline checks passed");
  await page.close();
}

(async () => {
  const browser = await chromium.launch({executablePath:process.env.CHROME_BIN, headless:true});
  try {
    for (const [locale,width] of [["ja-JP",1280],["en-US",375],["ja-JP",320]])
      await exercise(browser, locale, width, process.argv[2]);
  } finally {
    await browser.close();
  }
})().catch(e => {console.error(e); process.exitCode = 1;});
