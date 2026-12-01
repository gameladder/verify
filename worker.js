// verify.gameladder.io serves site/index.html straight from this public repository, so the live page is
// always exactly what is committed here. Any other path redirects to the repository.
const SRC = "https://raw.githubusercontent.com/gameladder/verify/main/site/index.html";
export default {
  async fetch(request) {
    const url = new URL(request.url);
    if (url.pathname !== "/" && url.pathname !== "/index.html") {
      return Response.redirect("https://github.com/gameladder/verify", 302);
    }
    const r = await fetch(SRC, { cf: { cacheTtl: 300, cacheEverything: true } });
    if (!r.ok) return new Response("verify.gameladder.io: source unavailable (" + r.status + ")", { status: 502 });
    return new Response(r.body, { headers: {
      "content-type": "text/html; charset=utf-8",
      "cache-control": "public, max-age=300",
      "x-source": SRC,
      "x-content-type-options": "nosniff",
      "referrer-policy": "no-referrer"
    }});
  }
};
