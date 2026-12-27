From Coq Require Import btauto.Btauto.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutPtwNextHit HumaDutMatchFtqLogic HumaDutCapture HumaDutPrfEdge HumaDutCsrIrq.
Module PipelineLoadHeldMmLlcMath.
Definition count st:=word st 268598.
Definition pop st:=flag st 196164.
Definition plus x b:=(x+Z.b2z b) mod 16.
Definition minus x b:=(x-Z.b2z b) mod 16.
Definition a st:=flag st 196167.
Definition b st:=flag st 196170.
Definition c st:=flag st 196173.
Definition x st:=minus (count st) (pop st).
Definition y st:=plus (x st) (a st).
Definition z st:=plus (y st) (b st).
Definition sum st:=plus (z st) (c st).
Definition shift (k:Z):=join 4 1 (RV.lit 3 0) (node k).
Ltac cases4 n :=
 assert (K:n=Z.of_nat (Z.to_nat n)) by lia;
 rewrite K;remember (Z.to_nat n) as i;
 do 16 (destruct i;[reflexivity|]);lia.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B:=(PhysicalGuard.read d st).
Local Notation G:=(good d st 4).
Lemma adder k p n a v m j (r:bool):
 row_at cells p n=Some (assignment k 4 (VExprBinOp (if r then VBinAdd else VBinSub) (node a) (shift m))) ->
 G (node a) v -> B m j ->
 G (node k) (if r then plus v j else minus v j).
Proof.
 intros T [V X] Y. split.
 - destruct r;apply Z.mod_pos_bound;lia.
 - apply (compute _ _ H _ _ _ _ _ _ T).
   unfold ev,shift,node,join,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold ev,node in X. cbn [evalExpr] in X. unfold PhysicalGuard.read in Y. rewrite X,Y.
   destruct r,j;cases4 v.
Qed.
Lemma xp:G (node 196165) (x st).
Proof. exact (adder 196165 107 81 268598 (count st) 196164 (pop st) false ltac:(vm_compute;reflexivity)
 (PhysicalPc.get _ _ H 268598 4 871 1335 ltac:(vm_compute;auto))
 (tap_bit _ _ H 196164 102 657 ltac:(vm_compute;auto))). Qed.
Lemma yp:G (node 196168) (y st).
Proof. exact (adder 196168 130 425 196165 (x st) 196167 (a st) true ltac:(vm_compute;reflexivity) xp
 (tap_bit _ _ H 196167 128 303 ltac:(vm_compute;auto))). Qed.
Lemma zp:G (node 196171) (z st).
Proof. exact (adder 196171 247 67 196168 (y st) 196170 (b st) true ltac:(vm_compute;reflexivity) yp
 (tap_bit _ _ H 196170 222 57 ltac:(vm_compute;auto))). Qed.
Lemma total:G (node 196174) (sum st).
Proof. exact (adder 196174 254 8 196171 (z st) 196173 (c st) true ltac:(vm_compute;reflexivity) zp
 (tap_bit _ _ H 196173 250 1001 ltac:(vm_compute;auto))). Qed.
End Logic.
End PipelineLoadHeldMmLlcMath.

