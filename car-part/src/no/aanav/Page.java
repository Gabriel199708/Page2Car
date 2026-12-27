package no.aanav;

import android.content.Context;
import android.view.View;
import android.webkit.WebSettings;
import android.webkit.WebView;

import java.io.BufferedReader;
import java.io.IOException;
import java.io.InputStreamReader;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.List;

/** Reads assets/aa-nav.txt, written by the script: which page to show and which buttons the car gets. */
final class Page {
    String url = "file:///android_asset/index.html";
    String start;
    final List<String> titles = new ArrayList<String>();
    final List<String> scripts = new ArrayList<String>();

    static Page load(Context context) {
        Page p = new Page();
        try (BufferedReader r = new BufferedReader(new InputStreamReader(
                context.getAssets().open("aa-nav.txt"), StandardCharsets.UTF_8))) {
            for (String l = r.readLine(); l != null; l = r.readLine()) {
                String[] f = l.split("\t", 3);
                if (f[0].equals("url")) p.url = f[1];
                else if (f[0].equals("start")) p.start = f[1];
                else if (f[0].equals("knapp")) {
                    p.titles.add(f[1]);
                    p.scripts.add(f[2]);
                }
            }
        } catch (IOException e) {
            throw new IllegalStateException("Mangler aa-nav.txt", e);
        }
        return p;
    }

    static WebView create(Context context) {
        WebView web = new WebView(context);
        web.setBackgroundColor(0xFF000000);
        web.setOverScrollMode(View.OVER_SCROLL_NEVER);
        WebSettings s = web.getSettings();
        s.setJavaScriptEnabled(true);
        s.setDomStorageEnabled(true);
        s.setMediaPlaybackRequiresUserGesture(false);
        s.setTextZoom(100);
        return web;
    }

    private Page() {}
}
