# page2car

Turn an APK that shows a local HTML page into an Android Auto navigation-type app.
One Python file, no Android SDK needed.

![The page2car window](docs/window.png)

The script takes the page out of `assets/` in the APK and puts it in a new, signed APK. In Android Auto
the page is drawn on the surface where a navigation app normally draws its map.

The page used as the example here, a Christmas fireplace:

![Fireplace page](docs/fireplace.jpg)

## Status

Experimental, but tested by the author in a real car (an Audi with Android Auto). Other cars and phones may
behave differently, so reports are welcome in Issues. The app still has to be accepted by Android Auto, see
[Getting it into the car](#getting-it-into-the-car).

## Safety

An app made with page2car is not blocked when the car is moving, and there is no built-in driving lock.
Do not use it for video, games or anything else that takes the driver's eyes off the road. You are
responsible for what you show and for following the law where you drive.

## How to use it

1. Install [Python](https://www.python.org/downloads/) 3.8 or newer. Nothing else is needed.
2. Download `page2car.py` and double-click it. (`page2car-no.py` is the same tool in Norwegian.)
3. Pick an APK, check the name and the buttons, and press **Create APK**.

A sample APK is included: `Fireplace.apk` is a simple HTML fireplace you can use to try the script.

If something goes wrong, the details are in `page2car-error-log.txt` next to the script.

From the command line:

```
python page2car.py Fireplace.apk --button "Wood=#ved" --button "Fire=next:#seg button" --hide "#bar"
```

| Button target | What it does |
|---|---|
| `#id` or any CSS selector | clicks that element on the page |
| `next:SELECTOR` | steps to the next choice in a group |
| `js:CODE` | runs JavaScript on the page |

Android Auto allows up to four buttons. You cannot touch the page itself on the car screen.

## Getting it into the car

Installed straight from the file, the app shows on the phone. Google says apps built with its car library
must come from a trusted source such as Google Play to show in a real car, and that the "Unknown sources"
setting does not cover them ([Google's documentation](https://developer.android.com/training/cars/testing)).

There are two ways around this:

**UnknownAuto** (recommended for personal use): [UnknownAuto](https://github.com/GitMag/UnknownAuto) is
a free, open-source app that sets the "installed from Google Play" mark on the phone itself, using
[Shizuku](https://shizuku.rikka.app/). It works on Android 11 and newer, needs no computer and no
Google Play account. Install Shizuku, pair the phone with itself through Wireless debugging, then load
the APK in UnknownAuto and tap Install.

**Internal app sharing**: Upload the APK through the
[Play Console](https://play.google.com/console/) and share it internally. This is an official Google
feature and does not require a public listing. A public release would probably be rejected, since the
app is declared as navigation without giving directions.

## Limits

- Only works for APKs with an HTML page in `assets/`. Ordinary apps cannot be converted.
- Only the files in `assets/` are carried over, not other code in the APK.
- The new app has no internet access.
- Only use it on apps you have the rights to.

## Keep your key

The first run creates `page2car-key.pem`. You need the same key to update apps you have already installed.
Never share it or upload it.

## How it works

The ready-made car part is embedded in the script. Its source is in [`car-part`](car-part), and
`bash car-part/build.sh --check` rebuilds it and compares it with what is inside the scripts.

## License

Apache License 2.0, see [LICENSE](LICENSE). Includes parts of Google's androidx.car.app, see [NOTICE](NOTICE).

Not affiliated with or endorsed by Google. Android Auto and Google Play are trademarks of Google LLC.
