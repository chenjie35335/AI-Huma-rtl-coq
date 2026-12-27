From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutGuard.

Import HumaNative.

From Huma Require Import HumaDutRobFlags.

Module NpcDeepStaTlbThreshold.
Import Select.
Record source:=S0 { va:link; pageReg:link; offset_:Z; regwidth:Z; level:tap; scale:link; amount:link }.
Definition mul p:=VExprBinOp VBinMul (sign (RV.num 10))
  (sign (join 32 1 (RV.lit 31 0) (tap_expr 1 (level p)))).
Definition add p:=VExprBinOp VBinAdd (sign (RV.num 12)) (sign (op (scale p))).
Definition threshold p n:=VExprBinOp VBinLt (sign (RV.num (Z.of_nat n))) (sign (op (amount p))).
Definition valid p:=proper 1 (level p) /\ drives (scale p) 32 (mul p) /\ drives (amount p) 32 (add p).
Definition large st p:=(pick st 1 (level p)=?1).
Definition use_va st p n:=Nat.ltb n 12 || large st p.
Lemma limit d st p:observed d st -> valid p ->
 rd d st (id (amount p))=value 32 (if large st p then 22 else 12).
Proof.
 intros H [P [A B]]. pose proof (RobFlags.bit_at d st H _ P) as X.
 assert (Y:rd d st (id (scale p))=value 32 (if large st p then 10 else 0)).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ A).
   unfold ev,RV.resize,RV.cast,mul,sign,join. unfold RV.cast. cbn [evalExpr].
   unfold ev in X. rewrite X. unfold large. destruct (pick _ _ _=?1);reflexivity. }
 apply (Frame.compute _ _ H _ _ _ _ _ _ B).
 unfold ev,RV.resize,RV.cast,add,sign,op,node. cbn [evalExpr]. unfold rd in Y.
 rewrite Y. destruct (large st p);reflexivity.
Qed.
Lemma choose d st p k n:observed d st -> valid p -> (n<22)%nat ->
 drives k 1 (threshold p n) -> PhysicalGuard.read d st (id k) (use_va st p n).
Proof.
 intros H V N K. pose proof (limit _ _ _ H V) as A.
 apply (Frame.compute _ _ H _ _ _ _ _ _ K).
 unfold ev,RV.resize,RV.cast,threshold,sign,op,node,use_va. cbn [evalExpr]. unfold rd in A. rewrite A.
 do 22 (destruct n;[destruct (large st p);reflexivity|]);lia.
Qed.
End NpcDeepStaTlbThreshold.
