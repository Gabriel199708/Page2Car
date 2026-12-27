package no.aanav;

import android.content.Intent;

import androidx.car.app.Screen;
import androidx.car.app.Session;

public class NavSession extends Session {
    @Override
    public Screen onCreateScreen(Intent intent) {
        return new NavScreen(getCarContext());
    }
}
