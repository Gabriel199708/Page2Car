package no.aanav;

import androidx.car.app.CarAppService;
import androidx.car.app.Session;
import androidx.car.app.validation.HostValidator;

/** Entry point for Android Auto. Only lets Google's own hosts in. */
public class NavService extends CarAppService {
    @Override
    public HostValidator createHostValidator() {
        return new HostValidator.Builder(getApplicationContext())
                .addAllowedHosts(androidx.car.app.R.array.hosts_allowlist_sample)
                .build();
    }

    @Override
    public Session onCreateSession() {
        return new NavSession();
    }
}
