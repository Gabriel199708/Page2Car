package no.aanav;

import android.app.Presentation;
import android.content.Context;
import android.hardware.display.DisplayManager;
import android.hardware.display.VirtualDisplay;
import android.os.Bundle;
import android.util.Log;
import android.view.Display;
import android.view.Surface;
import android.webkit.RenderProcessGoneDetail;
import android.webkit.WebView;
import android.webkit.WebViewClient;

import androidx.car.app.AppManager;
import androidx.car.app.CarContext;
import androidx.car.app.Screen;
import androidx.car.app.SurfaceCallback;
import androidx.car.app.SurfaceContainer;
import androidx.car.app.model.Action;
import androidx.car.app.model.ActionStrip;
import androidx.car.app.model.Template;
import androidx.car.app.navigation.model.NavigationTemplate;
import androidx.lifecycle.DefaultLifecycleObserver;
import androidx.lifecycle.LifecycleOwner;

/**
 * The page on the car screen. Android Auto gives us the surface where the map normally goes.
 * We put a virtual display on it and show the WebView there.
 */
public class NavScreen extends Screen implements SurfaceCallback, DefaultLifecycleObserver {
    private static final String TAG = "AaNav";

    private VirtualDisplay display;
    private PagePresentation shown;
    private final Page page;
    private int width, height, dpi;

    public NavScreen(CarContext context) {
        super(context);
        page = Page.load(context);
        getLifecycle().addObserver(this);
    }

    @Override
    public void onCreate(LifecycleOwner owner) {
        getCarContext().getCarService(AppManager.class).setSurfaceCallback(this);
    }

    @Override
    public void onDestroy(LifecycleOwner owner) {
        release();
    }

    @Override
    public Template onGetTemplate() {
        ActionStrip.Builder strip = new ActionStrip.Builder();
        for (int i = 0; i < page.titles.size(); i++) strip.addAction(button(page.titles.get(i), page.scripts.get(i)));
        return new NavigationTemplate.Builder().setActionStrip(strip.build()).build();
    }

    private Action button(String title, final String script) {
        return new Action.Builder().setTitle(title).setOnClickListener(() -> {
            if (shown != null) shown.run(script);
        }).build();
    }

    @Override
    public void onSurfaceAvailable(SurfaceContainer c) {
        Surface surface = c.getSurface();
        Log.i(TAG, "Flate " + c.getWidth() + "x" + c.getHeight() + " dpi " + c.getDpi());
        if (surface == null || !surface.isValid() || c.getWidth() <= 0 || c.getHeight() <= 0) return;

        // Same size as last time: let the page carry on on the new surface.
        if (display != null && c.getWidth() == width && c.getHeight() == height && c.getDpi() == dpi) {
            display.setSurface(surface);
            shown.pause(false);
            return;
        }
        release();
        width = c.getWidth();
        height = c.getHeight();
        dpi = c.getDpi();
        try {
            DisplayManager dm = (DisplayManager) getCarContext().getSystemService(Context.DISPLAY_SERVICE);
            display = dm.createVirtualDisplay("AaNav", width, height, dpi > 0 ? dpi : 160, surface,
                    DisplayManager.VIRTUAL_DISPLAY_FLAG_OWN_CONTENT_ONLY
                            | DisplayManager.VIRTUAL_DISPLAY_FLAG_PRESENTATION);
            shown = new PagePresentation(getCarContext(), display.getDisplay(), page);
            shown.show();
        } catch (RuntimeException e) {
            Log.e(TAG, "Fikk ikke vist siden", e);
            release();
        }
    }

    @Override
    public void onSurfaceDestroyed(SurfaceContainer c) {
        if (shown != null) shown.pause(true);
        if (display != null) display.setSurface(null);
    }

    private void release() {
        if (shown != null) {
            shown.close();
            shown = null;
        }
        if (display != null) {
            display.release();
            display = null;
        }
    }

    private static final class PagePresentation extends Presentation {
        private final Page page;
        private WebView web;

        PagePresentation(Context context, Display display, Page page) {
            super(context, display);
            this.page = page;
        }

        @Override
        protected void onCreate(Bundle state) {
            super.onCreate(state);
            load();
        }

        private void load() {
            web = Page.create(getContext());
            web.setWebViewClient(new WebViewClient() {
                @Override
                public void onPageFinished(WebView view, String url) {
                    if (page.start != null) view.evaluateJavascript(page.start, null);
                }

                @Override
                public boolean onRenderProcessGone(WebView view, RenderProcessGoneDetail detail) {
                    if (web != null) {
                        web.destroy();
                        load();
                    }
                    return true;
                }
            });
            setContentView(web);
            web.loadUrl(page.url);
        }

        void run(String script) {
            if (web != null) web.evaluateJavascript(script, null);
        }

        void pause(boolean pause) {
            if (web == null) return;
            if (pause) web.onPause(); else web.onResume();
        }

        void close() {
            WebView w = web;
            web = null;
            dismiss();
            if (w != null) w.destroy();
        }
    }
}
