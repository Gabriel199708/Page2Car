"""Makes AIDL output from Ubuntu's older compiler answer getInterfaceVersion, like Google's own build does."""
import pathlib, re, sys

for f in pathlib.Path(sys.argv[1]).rglob("*.java"):
    s = f.read_text()
    if "extends android.os.IInterface" not in s:
        continue

    def sub(pattern, new, flags=0):
        global s
        s, n = re.subn(pattern, lambda m: m.group(0) + new if pattern[-2:] == "{)" else new + m.group(0), s, count=1, flags=flags)
        assert n == 1, (f, pattern)

    sub(r"(extends android\.os\.IInterface\n\{)", """
  public static final int VERSION = 1;
  public int getInterfaceVersion() throws android.os.RemoteException;""")
    sub(r"(public static class Default implements [^\n]*\n\s*\{)", """
    @Override public int getInterfaceVersion(){return 0;}""")
    sub(r"(private static class Proxy implements [^\n]*\n\s*\{)", """
      private int mCachedVersion = -1;
      @Override public int getInterfaceVersion() throws android.os.RemoteException {
        if (mCachedVersion == -1) {
          android.os.Parcel data = android.os.Parcel.obtain(), reply = android.os.Parcel.obtain();
          try { data.writeInterfaceToken(DESCRIPTOR);
            mRemote.transact(TRANSACTION_getInterfaceVersion, data, reply, 0);
            reply.readException(); mCachedVersion = reply.readInt();
          } finally { reply.recycle(); data.recycle(); }
        }
        return mCachedVersion;
      }""")
    sub(r"case INTERFACE_TRANSACTION:", """case TRANSACTION_getInterfaceVersion:
        {
          data.enforceInterface(descriptor);
          reply.writeNoException();
          reply.writeInt(getInterfaceVersion());
          return true;
        }
        """)
    sub(r"static final int TRANSACTION_\w+ =", """static final int TRANSACTION_getInterfaceVersion = (android.os.IBinder.FIRST_CALL_TRANSACTION + 16777214);
    """)
    f.write_text(s)
