"""Writes small stand-ins for the androidx classes the car library needs but Ubuntu does not package."""
import os,sys
R=sys.argv[1]+"/"
def w(c,s):
    p=R+c.replace('.','/')+'.java';os.makedirs(os.path.dirname(p),exist_ok=True)
    open(p,'w').write('package '+c.rsplit('.',1)[0]+';\n'+s)
C='@java.lang.annotation.Retention(java.lang.annotation.RetentionPolicy.CLASS) '
for n in('NonNull','Nullable'): w('org.jspecify.annotations.'+n,C+'@java.lang.annotation.Target(java.lang.annotation.ElementType.TYPE_USE) public @interface '+n+'{}')
for n in 'MainThread CallSuper ColorInt StringRes ArrayRes IntegerRes DrawableRes StyleRes ColorRes DimenRes AttrRes WorkerThread AnyThread Keep DoNotInline'.split(): w('androidx.annotation.'+n,C+'public @interface '+n+'{}')
w('androidx.annotation.VisibleForTesting',C+'public @interface VisibleForTesting{int otherwise() default 2;int PRIVATE=2;int PACKAGE_PRIVATE=3;int PROTECTED=4;int NONE=5;}')
w('androidx.annotation.RestrictTo',C+'public @interface RestrictTo{Scope[] value();enum Scope{LIBRARY,LIBRARY_GROUP,LIBRARY_GROUP_PREFIX,TESTS,SUBCLASSES}}')
w('androidx.annotation.IntDef',C+'public @interface IntDef{int[] value() default {};boolean flag() default false;boolean open() default false;}')
w('androidx.annotation.StringDef',C+'public @interface StringDef{String[] value() default {};boolean open() default false;}')
w('androidx.annotation.IntRange',C+'public @interface IntRange{long from() default Long.MIN_VALUE;long to() default Long.MAX_VALUE;}')
w('androidx.annotation.FloatRange',C+'public @interface FloatRange{double from() default 0;double to() default 0;boolean fromInclusive() default true;boolean toInclusive() default true;}')
w('androidx.annotation.RequiresApi',C+'public @interface RequiresApi{int value() default 1;int api() default 1;}')
w('androidx.annotation.RequiresPermission',C+'public @interface RequiresPermission{String value() default "";String[] allOf() default {};String[] anyOf() default {};boolean conditional() default false;}')
w('androidx.annotation.OptIn',C+'public @interface OptIn{Class<? extends java.lang.annotation.Annotation>[] markerClass();}')
w('androidx.annotation.RequiresOptIn',C+'public @interface RequiresOptIn{Level level() default Level.ERROR;enum Level{WARNING,ERROR}}')
w('com.google.errorprone.annotations.CanIgnoreReturnValue',C+'public @interface CanIgnoreReturnValue{}')
# --- lifecycle: same behaviour as androidx.lifecycle, only what the car library uses ---
w('androidx.lifecycle.LifecycleObserver','public interface LifecycleObserver{}')
w('androidx.lifecycle.LifecycleOwner','public interface LifecycleOwner{Lifecycle getLifecycle();}')
w('androidx.lifecycle.DefaultLifecycleObserver','public interface DefaultLifecycleObserver extends LifecycleObserver{'+''.join('default void on%s(LifecycleOwner owner){}'%x for x in 'Create Start Resume Pause Stop Destroy'.split())+'}')
w('androidx.lifecycle.Lifecycle','''public abstract class Lifecycle{
 public abstract void addObserver(LifecycleObserver o); public abstract void removeObserver(LifecycleObserver o); public abstract State getCurrentState();
 public enum State{DESTROYED,INITIALIZED,CREATED,STARTED,RESUMED; public boolean isAtLeast(State s){return compareTo(s)>=0;}}
 public enum Event{ON_CREATE,ON_START,ON_RESUME,ON_PAUSE,ON_STOP,ON_DESTROY,ON_ANY;
  public State getTargetState(){switch(this){case ON_CREATE:case ON_STOP:return State.CREATED;case ON_START:case ON_PAUSE:return State.STARTED;case ON_RESUME:return State.RESUMED;case ON_DESTROY:return State.DESTROYED;default:throw new IllegalArgumentException(this+"");}}
  static Event up(State s){switch(s){case INITIALIZED:return ON_CREATE;case CREATED:return ON_START;case STARTED:return ON_RESUME;default:return null;}}
  static Event down(State s){switch(s){case CREATED:return ON_DESTROY;case STARTED:return ON_STOP;case RESUMED:return ON_PAUSE;default:return null;}}
 }}''')
w('androidx.lifecycle.LifecycleRegistry','''import java.util.*;
public class LifecycleRegistry extends Lifecycle{
 private static final class Obs{final DefaultLifecycleObserver o;State s;Obs(DefaultLifecycleObserver o,State s){this.o=o;this.s=s;}}
 private final LifecycleOwner owner; private State state=State.INITIALIZED; private final List<Obs> obs=new ArrayList<Obs>(); private boolean syncing,again;
 public LifecycleRegistry(LifecycleOwner o){owner=o;}
 @Override public State getCurrentState(){return state;}
 public void setCurrentState(State s){state=s;sync();}
 public void handleLifecycleEvent(Event e){setCurrentState(e.getTargetState());}
 @Override public void addObserver(LifecycleObserver o){
  if(!(o instanceof DefaultLifecycleObserver))throw new IllegalArgumentException("Only DefaultLifecycleObserver is supported: "+o);
  for(Obs x:obs)if(x.o==o)return;
  obs.add(new Obs((DefaultLifecycleObserver)o,state==State.DESTROYED?State.DESTROYED:State.INITIALIZED));sync();}
 @Override public void removeObserver(LifecycleObserver o){for(Iterator<Obs> i=obs.iterator();i.hasNext();)if(i.next().o==o){i.remove();return;}}
 private void sync(){
  if(syncing){again=true;return;}
  syncing=true;
  try{do{again=false;
   List<Obs> l=new ArrayList<Obs>(obs);
   for(int i=l.size()-1;i>=0;i--){Obs x=l.get(i);while(!again&&x.s.compareTo(state)>0&&obs.contains(x)){Event e=Event.down(x.s);if(e==null){x.s=state;break;}x.s=e.getTargetState();fire(x,e);}}
   for(int i=0;i<l.size();i++){Obs x=l.get(i);while(!again&&x.s.compareTo(state)<0&&obs.contains(x)){Event e=Event.up(x.s);if(e==null)break;x.s=e.getTargetState();fire(x,e);}}
  }while(again);}finally{syncing=false;}}
 private void fire(Obs x,Event e){switch(e){case ON_CREATE:x.o.onCreate(owner);break;case ON_START:x.o.onStart(owner);break;case ON_RESUME:x.o.onResume(owner);break;case ON_PAUSE:x.o.onPause(owner);break;case ON_STOP:x.o.onStop(owner);break;case ON_DESTROY:x.o.onDestroy(owner);break;default:}}
}''')
w('androidx.activity.OnBackPressedCallback','''public abstract class OnBackPressedCallback{private boolean on; public OnBackPressedCallback(boolean e){on=e;} public final boolean isEnabled(){return on;} public final void setEnabled(boolean e){on=e;} public abstract void handleOnBackPressed();}''')
w('androidx.activity.OnBackPressedDispatcher','''public final class OnBackPressedDispatcher{private final Runnable fallback;private final java.util.ArrayDeque<OnBackPressedCallback> cbs=new java.util.ArrayDeque<OnBackPressedCallback>();
 public OnBackPressedDispatcher(Runnable f){fallback=f;} public void addCallback(OnBackPressedCallback c){cbs.addFirst(c);}
 public void onBackPressed(){for(OnBackPressedCallback c:cbs)if(c.isEnabled()){c.handleOnBackPressed();return;} if(fallback!=null)fallback.run();}}''')
w('androidx.core.content.ContextCompat','''public final class ContextCompat{ private static final java.util.concurrent.Executor MAIN=new java.util.concurrent.Executor(){final android.os.Handler h=new android.os.Handler(android.os.Looper.getMainLooper());public void execute(Runnable r){h.post(r);}};
 public static java.util.concurrent.Executor getMainExecutor(android.content.Context c){return MAIN;}}''')
w('com.google.common.collect.ImmutableSet','''public final class ImmutableSet<E> extends java.util.AbstractSet<E>{private final java.util.LinkedHashSet<E> s=new java.util.LinkedHashSet<E>();
 @SafeVarargs public static <E> ImmutableSet<E> of(E... e){ImmutableSet<E> r=new ImmutableSet<E>();r.s.addAll(java.util.Arrays.asList(e));return r;}
 public java.util.Iterator<E> iterator(){return java.util.Collections.unmodifiableSet(s).iterator();} public int size(){return s.size();} public boolean contains(Object o){return s.contains(o);}}''')
w('androidx.core.graphics.drawable.IconCompat','''import android.os.*;import android.graphics.*;import android.content.res.ColorStateList;
/** Subset of androidx IconCompat. toBundle uses the same format. */
public class IconCompat{
 public static final int TYPE_UNKNOWN=-1,TYPE_BITMAP=1,TYPE_RESOURCE=2,TYPE_DATA=3,TYPE_URI=4,TYPE_ADAPTIVE_BITMAP=5,TYPE_URI_ADAPTIVE_BITMAP=6;
 private final int mType;private Object mObj1;private int mInt1,mInt2;private String mString1;private ColorStateList mTintList;private PorterDuff.Mode mTintMode=PorterDuff.Mode.SRC_IN;
 private IconCompat(int t){mType=t;}
 public static IconCompat createWithResource(android.content.Context c,int id){if(id==0)throw new IllegalArgumentException("id 0");IconCompat i=new IconCompat(TYPE_RESOURCE);i.mInt1=id;i.mObj1=c.getPackageName();i.mString1=c.getPackageName();return i;}
 public static IconCompat createWithBitmap(Bitmap b){IconCompat i=new IconCompat(TYPE_BITMAP);i.mObj1=b;return i;}
 public int getType(){return mType;} public int getResId(){return mInt1;} public String getResPackage(){return mString1;} public android.net.Uri getUri(){return android.net.Uri.parse((String)mObj1);} public Bitmap getBitmap(){return mObj1 instanceof Bitmap?(Bitmap)mObj1:null;}
 public IconCompat setTintList(ColorStateList l){mTintList=l;return this;}
 public Bundle toBundle(){Bundle b=new Bundle();switch(mType){case TYPE_BITMAP:case TYPE_ADAPTIVE_BITMAP:case TYPE_UNKNOWN:b.putParcelable("obj",(Parcelable)mObj1);break;case TYPE_DATA:b.putByteArray("obj",(byte[])mObj1);break;default:b.putString("obj",(String)mObj1);}
  b.putInt("type",mType);b.putInt("int1",mInt1);b.putInt("int2",mInt2);b.putString("string1",mString1);if(mTintList!=null)b.putParcelable("tint_list",mTintList);return b;}
 public static IconCompat createFromBundle(Bundle b){IconCompat i=new IconCompat(b.getInt("type"));i.mInt1=b.getInt("int1");i.mInt2=b.getInt("int2");i.mString1=b.getString("string1");if(b.containsKey("tint_list"))i.mTintList=(ColorStateList)b.getParcelable("tint_list");
  switch(i.mType){case TYPE_BITMAP:case TYPE_ADAPTIVE_BITMAP:case TYPE_UNKNOWN:i.mObj1=b.getParcelable("obj");break;case TYPE_DATA:i.mObj1=b.getByteArray("obj");break;case TYPE_RESOURCE:case TYPE_URI:case TYPE_URI_ADAPTIVE_BITMAP:i.mObj1=b.getString("obj");break;default:return null;}return i;}
}''')
w('androidx.car.app.CarAppPermissionActivity','/** The app never asks for permissions from the car screen. */ public class CarAppPermissionActivity extends android.app.Activity{}')
w('androidx.core.app.Person','public class Person{public android.os.Bundle toBundle(){return new android.os.Bundle();} public static Person fromBundle(android.os.Bundle b){return new Person();}}')
w('android.support.v4.media.session.MediaSessionCompat','public class MediaSessionCompat{public static class Token{public android.os.Bundle toBundle(){return new android.os.Bundle();}}}')
w('androidx.core.location.LocationListenerCompat','public interface LocationListenerCompat extends android.location.LocationListener{default void onStatusChanged(String p,int s,android.os.Bundle e){} default void onProviderEnabled(String p){} default void onProviderDisabled(String p){}}')
w('com.google.common.collect.ImmutableMap','''public final class ImmutableMap<K,V> extends java.util.LinkedHashMap<K,V>{public static <K,V> Builder<K,V> builder(){return new Builder<K,V>();} public static class Builder<K,V>{final ImmutableMap<K,V> m=new ImmutableMap<K,V>();public Builder<K,V> put(K k,V v){m.put(k,v);return this;} public Builder<K,V> buildOrThrow(){return this;} public ImmutableMap<K,V> buildKeepingLast(){return m;} public ImmutableMap<K,V> build(){return m;}}}''')
