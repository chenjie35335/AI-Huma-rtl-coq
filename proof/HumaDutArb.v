From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
Module Arb.
Record channel := Channel { pos:Z; address:link; payload:link }.
Definition ports := [
  Channel 17 (L 255980 862 1248) (L 255999 862 1267);
  Channel 16 (L 255979 862 1247) (L 255998 862 1266);
  Channel 15 (L 255978 862 1246) (L 255997 862 1265);
  Channel 14 (L 255977 862 1245) (L 255996 862 1264);
  Channel 13 (L 255976 862 1244) (L 255995 862 1263);
  Channel 12 (L 255975 862 1243) (L 255994 862 1262);
  Channel 11 (L 255974 862 1242) (L 255993 862 1261);
  Channel 10 (L 255973 862 1241) (L 255992 862 1260);
  Channel 9 (L 255989 862 1257) (L 256008 862 1276);
  Channel 8 (L 255988 862 1256) (L 256007 862 1275);
  Channel 7 (L 255987 862 1255) (L 256006 862 1274);
  Channel 6 (L 255986 862 1254) (L 256005 862 1273);
  Channel 5 (L 255985 862 1253) (L 256004 862 1272);
  Channel 4 (L 255984 862 1252) (L 256003 862 1271);
  Channel 3 (L 255983 862 1251) (L 256002 862 1270);
  Channel 2 (L 255982 862 1250) (L 256001 862 1269);
  Channel 1 (L 255981 862 1249) (L 256000 862 1268);
  Channel 0 (L 255972 862 1240) (L 255991 862 1259)].
Definition wen c := Tap 256009 18 (Some (pos c)) 862 1277.
Definition valid c := proper 1 (wen c) /\ atwidth (address c) 7 /\ atwidth (payload c) 32.
Lemma checked : Forall valid ports.
Proof. do 18 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Record path := Path { cmp:link; gate:link; masked:link; total:link }.
Definition tag_test a c : RV.expr :=
  if a =? 0 then VExprUniOp VUniNot (op (address c))
  else VExprBinOp VBinEq (op (address c)) (RV.lit 7 a).
Definition double w e := join (2*w) w e e.
Definition fill e := double 16 (double 8 (double 4 (double 2 (double 1 e)))).
Definition stage a c p :=
  drives (cmp p) 1 (tag_test a c) /\
  drives (gate p) 1 (la (tap_expr 1 (wen c)) (op (cmp p))) /\
  drives (masked p) 32 (VExprBinOp VBinBAnd (op (payload c)) (fill (op (gate p)))).
Definition head ps := match ps with [] => L 0 0 0 | p::_ => total p end.
Definition combine p tl :=
  match tl with
  | [] => total p = masked p
  | _ => drives (total p) 32 (VExprBinOp VBinBOr (op (head tl)) (op (masked p)))
  end.
Fixpoint chain a cs ps :=
  match cs,ps with
  | [],[] => True
  | c::rest,p::tl => stage a c p /\ combine p tl /\ chain a rest tl
  | _,_ => False end.
Definition packed es :=
  match es with
  | [a;b;c;d;e;f;g;h;i;j;k;l;m;n;o;p;q;r] =>
    join 18 16 (join 2 1 a b) (join 16 8 (Select.tree 1 c d e f g h i j) (Select.tree 1 k l m n o p q r))
  | _ => RV.lit 1 0 end.
Definition enabled ps := VExprUniOp VUniOr (packed (map (fun p => op (gate p)) ps)).
Definition wiring a r ps :=
  drives (enable r) 1 (enabled ps) /\ data r = head ps /\ chain a ports ps.
Definition hit st a c := (pick st 1 (wen c) =? 1) && (word st (id (address c)) =? a).
Definition term st a c := if hit st a c then word st (id (payload c)) else 0.
Definition merge st a cs := fold_right Z.lor 0 (map (term st a) cs).
Definition write st a :=
  if flag st PhysicalGuard.running then
    if existsb (hit st a) ports then Some (merge st a ports) else None
  else Some 0.
End Arb.
