#!/bin/bash
# Rebuilds the Android Auto part that is embedded in page2car.py. Ubuntu 24.04, no Android SDK needed:
#   sudo apt install git zip openjdk-21-jdk-headless aapt aidl dalvik-exchange libandroid-23-java libasm-java android-framework-res
#   ./build.sh --check    build and compare with what is inside the scripts
#   ./build.sh            build and put the result into the scripts
set -eo pipefail
cd "$(dirname "$0")"; HERE=$PWD; O=$HERE/out
COMMIT=81a15b38f0c76e5c8f3c242ba72e4bcda1daaa32   # androidx, car library 1.9.0-alpha04
SDK=/usr/lib/android-sdk/platforms/android-23; ASM=/usr/share/java/asm-all.jar
FRAMEWORK=/usr/share/android-framework-res/framework-res.apk
rm -rf "$O"; mkdir -p "$O"/{cls,tool,r,gen,stub,lib,lres/values}

# Google's car library, from source
if [ ! -d androidx ]; then
  git init -q androidx; git -C androidx remote add origin https://github.com/androidx/androidx.git
  git -C androidx sparse-checkout set car/app/app/src/main
  git -C androidx fetch -q --depth 1 --filter=blob:none origin $COMMIT; git -C androidx checkout -q FETCH_HEAD
fi
L=$HERE/androidx/car/app/app/src/main
cp -r "$L/java" "$O/lib/"; rm "$O/lib/java/androidx/car/app/CarAppPermissionActivity.java"
cp "$L"/res/values/{attrs,colors,config,integers}.xml "$O/lres/values/"
sed -i 's|<resources>|<resources><string name="car_app_library_version">1.9.0-alpha04</string>|' "$O/lres/values/config.xml"
cp -r "$L/stableAidl" "$O/aidl"; cd "$O/aidl"
find . -name '*.aidl' -exec sed -i 's/^@JavaPassthrough.*$//' {} +
for f in $(find . -name '*.aidl' ! -name Bundleable.aidl); do aidl -I. -p$SDK/framework.aidl -o"$O/gen" "$f"; done
cd "$HERE"; python3 tool/fix_aidl.py "$O/gen"; python3 tool/make_stubs.py "$O/stub"

# Helper that adds newer Android names to the API 23 jar and converts lambdas
javac -nowarn -cp $ASM -d "$O/tool" tool/Tool.java
java -cp $ASM:"$O/tool" Tool jar $SDK/android.jar "$O/android.jar"

aapt2 compile --dir "$O/lres" -o "$O/lib.zip"; aapt2 compile --dir res -o "$O/app.zip"
aapt2 link -o "$O/template.zip" -I $FRAMEWORK --manifest AndroidManifest.xml --java "$O/r" --extra-packages androidx.car.app \
  --auto-add-overlay -0 arsc -0 png --min-sdk-version 28 --target-sdk-version 36 "$O/lib.zip" "$O/app.zip"
javac -proc:none -nowarn -source 8 -target 8 -cp "$O/android.jar" -sourcepath "src:$O/stub:$O/lib/java:$O/gen:$O/r" \
  -d "$O/cls" src/no/aanav/*.java 2>"$O/javac.log" || { cat "$O/javac.log"; exit 1; }
java -cp $ASM:"$O/tool" Tool desugar "$O/cls"
dalvik-exchange --dex --min-sdk-version=28 --output="$O/classes.dex" "$O/cls"
cd "$O"; echo 7 > car-app-api.level; zip -q -X template.zip classes.dex car-app-api.level
python3 ../tool/embed.py "$O/template.zip" "$@"
