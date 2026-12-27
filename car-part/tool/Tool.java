import org.objectweb.asm.*;import org.objectweb.asm.tree.*;import java.io.*;import java.nio.file.*;import java.util.*;import java.util.zip.*;
import static org.objectweb.asm.Opcodes.*;
/** jar: adds newer Android names to the API 23 stub jar. desugar: turns lambdas into plain classes (Android has no LambdaMetafactory). */
public class Tool{
 static ClassNode read(byte[] b){ClassNode n=new ClassNode();new ClassReader(b).accept(n,0);return n;}
 static byte[] write(ClassNode n){ClassWriter w=new ClassWriter(0);n.accept(w);return w.toByteArray();}
 public static void main(String[] a)throws Exception{if(a[0].equals("jar"))jar(a[1],a[2]);else desugar(Paths.get(a[1]));}
 static void c(ClassNode n,String name,int v){for(FieldNode f:n.fields)if(f.name.equals(name))return;n.fields.add(new FieldNode(ACC_PUBLIC|ACC_STATIC|ACC_FINAL,name,"I",null,v));}
 static void m(ClassNode n,int acc,String name,String d){for(MethodNode x:n.methods)if(x.name.equals(name)&&x.desc.equals(d))return;MethodNode x=new MethodNode(acc,name,d,null,null);if((acc&ACC_ABSTRACT)==0){x.instructions.add(new InsnNode(ACONST_NULL));x.instructions.add(new InsnNode(ATHROW));x.maxStack=1;x.maxLocals=12;}n.methods.add(x);}
 static ClassNode cls(int acc,String name){ClassNode n=new ClassNode();n.version=52;n.access=acc;n.name=name;n.superName="java/lang/Object";return n;}
 static void jar(String in,String out)throws Exception{
  try(ZipFile z=new ZipFile(in);ZipOutputStream o=new ZipOutputStream(new FileOutputStream(out))){
   for(ZipEntry e:Collections.list(z.entries())){if(!e.getName().endsWith(".class"))continue;byte[] b=z.getInputStream(e).readAllBytes();ClassNode n=null;
    switch(e.getName()){
     case "android/os/Build$VERSION_CODES.class":n=read(b);String[] k={"N","N_MR1","O","O_MR1","P","Q","R","S","S_V2","TIRAMISU","UPSIDE_DOWN_CAKE","VANILLA_ICE_CREAM"};for(int i=0;i<k.length;i++)c(n,k[i],24+i);break;
     case "android/content/pm/PackageInfo.class":n=read(b);n.fields.add(new FieldNode(ACC_PUBLIC,"signingInfo","Landroid/content/pm/SigningInfo;",null,null));break;
     case "android/content/pm/PackageManager.class":n=read(b);c(n,"GET_SIGNING_CERTIFICATES",0x08000000);c(n,"MATCH_DISABLED_COMPONENTS",0x200);break;
     case "android/app/PendingIntent.class":n=read(b);c(n,"FLAG_ALLOW_UNSAFE_IMPLICIT_INTENT",1<<24);break;
     case "android/location/LocationManager.class":n=read(b);n.fields.add(new FieldNode(ACC_PUBLIC|ACC_STATIC|ACC_FINAL,"FUSED_PROVIDER","Ljava/lang/String;",null,"fused"));break;
     case "android/content/Intent.class":n=read(b);m(n,ACC_PUBLIC,"setIdentifier","(Ljava/lang/String;)Landroid/content/Intent;");break;
     case "android/app/ActivityOptions.class":n=read(b);m(n,ACC_PUBLIC,"setLaunchDisplayId","(I)Landroid/app/ActivityOptions;");break;
     case "android/webkit/WebViewClient.class":n=read(b);m(n,ACC_PUBLIC,"onRenderProcessGone","(Landroid/webkit/WebView;Landroid/webkit/RenderProcessGoneDetail;)Z");break;
     case "android/view/WindowManager$LayoutParams.class":n=read(b);n.fields.add(new FieldNode(ACC_PUBLIC,"layoutInDisplayCutoutMode","I",null,null));c(n,"LAYOUT_IN_DISPLAY_CUTOUT_MODE_SHORT_EDGES",1);break;
     case "android/view/Window.class":n=read(b);m(n,ACC_PUBLIC,"getInsetsController","()Landroid/view/WindowInsetsController;");break;
     case "android/view/WindowInsets.class":n=read(b);n.innerClasses.add(new InnerClassNode("android/view/WindowInsets$Type","android/view/WindowInsets","Type",ACC_PUBLIC|ACC_STATIC|ACC_FINAL));break;
    }
    o.putNextEntry(new ZipEntry(e.getName()));o.write(n==null?b:write(n));}
   ClassNode s=cls(ACC_PUBLIC|ACC_FINAL|ACC_SUPER,"android/content/pm/SigningInfo");for(String x:new String[]{"getSigningCertificateHistory","getApkContentsSigners"})m(s,ACC_PUBLIC,x,"()[Landroid/content/pm/Signature;");m(s,ACC_PUBLIC,"hasMultipleSigners","()Z");
   ClassNode r=cls(ACC_PUBLIC|ACC_ABSTRACT|ACC_SUPER,"android/webkit/RenderProcessGoneDetail");
   ClassNode i=cls(ACC_PUBLIC|ACC_INTERFACE|ACC_ABSTRACT,"android/view/WindowInsetsController");m(i,ACC_PUBLIC|ACC_ABSTRACT,"hide","(I)V");m(i,ACC_PUBLIC|ACC_ABSTRACT,"setSystemBarsBehavior","(I)V");c(i,"BEHAVIOR_SHOW_TRANSIENT_BARS_BY_SWIPE",2);
   ClassNode t=cls(ACC_PUBLIC|ACC_FINAL|ACC_SUPER,"android/view/WindowInsets$Type");m(t,ACC_PUBLIC|ACC_STATIC,"systemBars","()I");t.innerClasses.add(new InnerClassNode("android/view/WindowInsets$Type","android/view/WindowInsets","Type",ACC_PUBLIC|ACC_STATIC|ACC_FINAL));
   for(ClassNode n:new ClassNode[]{s,r,i,t}){o.putNextEntry(new ZipEntry(n.name+".class"));o.write(write(n));}
  }}
 static int made=0;
 static void desugar(Path dir)throws Exception{
  List<Path> l=new ArrayList<>();try(var s=Files.walk(dir)){s.filter(p->p.toString().endsWith(".class")).forEach(l::add);}
  for(Path p:l){ClassNode n=read(Files.readAllBytes(p));int k=0;Set<String> open=new HashSet<>();
   for(MethodNode mn:n.methods)for(AbstractInsnNode q:mn.instructions.toArray())if(q instanceof InvokeDynamicInsnNode){InvokeDynamicInsnNode d=(InvokeDynamicInsnNode)q;
    if(!d.bsm.getOwner().equals("java/lang/invoke/LambdaMetafactory"))throw new Error("unknown indy "+d.bsm+" in "+n.name);
    Handle h=(Handle)d.bsmArgs[1];Type sam=(Type)d.bsmArgs[0],inst=(Type)d.bsmArgs[2];Type[] cap=Type.getArgumentTypes(d.desc);String iface=Type.getReturnType(d.desc).getInternalName(),nm=n.name+"$$L"+k++;
    if(h.getOwner().equals(n.name))open.add(h.getName()+h.getDesc());
    ClassNode c=cls(ACC_FINAL|ACC_SYNTHETIC|ACC_SUPER,nm);c.interfaces.add(iface);
    if(d.bsm.getName().equals("altMetafactory")){int fl=(Integer)d.bsmArgs[3];if((fl&~1)!=0)throw new Error("alt "+fl);}
    StringBuilder cd=new StringBuilder("(");for(Type t:cap)cd.append(t);cd.append(")V");
    MethodNode in=new MethodNode(0,"<init>",cd.toString(),null,null);in.visitVarInsn(ALOAD,0);in.visitMethodInsn(INVOKESPECIAL,"java/lang/Object","<init>","()V",false);int v=1;
    for(int i=0;i<cap.length;i++){c.fields.add(new FieldNode(ACC_PRIVATE|ACC_FINAL,"f"+i,cap[i].getDescriptor(),null,null));in.visitVarInsn(ALOAD,0);in.visitVarInsn(cap[i].getOpcode(ILOAD),v);in.visitFieldInsn(PUTFIELD,nm,"f"+i,cap[i].getDescriptor());v+=cap[i].getSize();}
    in.visitInsn(RETURN);in.visitMaxs(3,v);c.methods.add(in);
    MethodNode x=new MethodNode(ACC_PUBLIC,d.name,sam.getDescriptor(),null,null);boolean nw=h.getTag()==H_NEWINVOKESPECIAL,st=h.getTag()==H_INVOKESTATIC;
    List<Type> want=new ArrayList<>();if(!nw&&!st)want.add(Type.getObjectType(h.getOwner()));want.addAll(Arrays.asList(Type.getArgumentTypes(h.getDesc())));
    if(nw){x.visitTypeInsn(NEW,h.getOwner());x.visitInsn(DUP);}int w=0,stack=2;
    for(int i=0;i<cap.length;i++){x.visitVarInsn(ALOAD,0);x.visitFieldInsn(GETFIELD,nm,"f"+i,cap[i].getDescriptor());stack+=cap[i].getSize();w++;}
    Type[] sa=sam.getArgumentTypes(),ia=inst.getArgumentTypes();v=1;
    for(int i=0;i<sa.length;i++){x.visitVarInsn(sa[i].getOpcode(ILOAD),v);v+=sa[i].getSize();stack+=2;conv(x,sa[i],ia[i],want.get(w++));}
    int op=st?INVOKESTATIC:nw?INVOKESPECIAL:h.isInterface()&&!h.getOwner().equals(n.name)?INVOKEINTERFACE:h.isInterface()?INVOKEINTERFACE:INVOKEVIRTUAL;
    x.visitMethodInsn(op,h.getOwner(),h.getName(),h.getDesc(),h.isInterface());
    Type hr=nw?Type.getObjectType(h.getOwner()):Type.getReturnType(h.getDesc()),sr=sam.getReturnType();
    if(sr.getSort()==Type.VOID){if(hr.getSize()==1)x.visitInsn(POP);else if(hr.getSize()==2)x.visitInsn(POP2);x.visitInsn(RETURN);}
    else{if(hr.getSort()<=Type.DOUBLE&&sr.getSort()>Type.DOUBLE)box(x,hr);else if(hr.getSort()>Type.DOUBLE&&sr.getSort()<=Type.DOUBLE)unbox(x,sr);x.visitInsn(sr.getOpcode(IRETURN));}
    x.visitMaxs(stack+2,v);c.methods.add(x);
    Files.write(dir.resolve(nm+".class"),write(c));made++;
    // new L(cap...) : the values are already on the stack, so use a static factory
    MethodNode f=new MethodNode(ACC_STATIC,"make",d.desc,null,null);f.visitTypeInsn(NEW,nm);f.visitInsn(DUP);v=0;for(Type t:cap){f.visitVarInsn(t.getOpcode(ILOAD),v);v+=t.getSize();}f.visitMethodInsn(INVOKESPECIAL,nm,"<init>",cd.toString(),false);f.visitInsn(ARETURN);f.visitMaxs(2+v,v);
    c.methods.add(f);Files.write(dir.resolve(nm+".class"),write(c));
    mn.instructions.set(q,new MethodInsnNode(INVOKESTATIC,nm,"make",d.desc,false));}
   if(k==0)continue;
   Set<String> was=new HashSet<>();
   for(MethodNode mn:n.methods)if(open.contains(mn.name+mn.desc)&&(mn.access&ACC_PRIVATE)!=0){mn.access&=~ACC_PRIVATE;if((n.access&ACC_INTERFACE)!=0)mn.access|=ACC_PUBLIC;else if((mn.access&ACC_STATIC)==0&&!mn.name.equals("<init>")){mn.access|=ACC_FINAL;was.add(mn.name+mn.desc);}}
   for(MethodNode mn:n.methods)for(AbstractInsnNode q:mn.instructions.toArray())if(q instanceof MethodInsnNode){MethodInsnNode z=(MethodInsnNode)q;if(z.getOpcode()==INVOKESPECIAL&&z.owner.equals(n.name)&&was.contains(z.name+z.desc))z.setOpcode(INVOKEVIRTUAL);}
   Files.write(p,write(n));}
  System.out.println("lambdas converted: "+made);}
 static void box(MethodNode x,Type t){String[] w={"","Boolean","Character","Byte","Short","Integer","Float","Long","Double"};String o="java/lang/"+w[t.getSort()];x.visitMethodInsn(INVOKESTATIC,o,"valueOf","("+t+")L"+o+";",false);}
 static void unbox(MethodNode x,Type t){String[] w={"","Boolean","Character","Byte","Short","Integer","Float","Long","Double"};String o="java/lang/"+w[t.getSort()];x.visitTypeInsn(CHECKCAST,o);x.visitMethodInsn(INVOKEVIRTUAL,o,t.getClassName()+"Value","()"+t,false);}
 static void conv(MethodNode x,Type from,Type inst,Type to){boolean fp=from.getSort()<=Type.DOUBLE,tp=to.getSort()<=Type.DOUBLE;if(fp&&!tp)box(x,from);else if(!fp&&tp)unbox(x,to);else if(!fp){Type t=inst.equals(from)?to:inst;if(!t.equals(from))x.visitTypeInsn(CHECKCAST,t.getInternalName());if(!to.equals(t)&&to.getSort()==Type.OBJECT&&!to.getInternalName().equals("java/lang/Object")){}}}
}
