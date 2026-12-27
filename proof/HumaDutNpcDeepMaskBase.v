From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutRobDoneBase.
Import Bus LoadLogic.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutStq.

From Huma Require Import HumaDutNpcDeepLifeWait HumaDutRobDoneRecovery HumaDutRobDoneOccupancy
 HumaDutRobDoneProgress.
Module NpcDeepMaskBase.
Definition shifted:=VExprBinOp VBinShl (RV.lit 32 1)
 (VExprCond (VExprBinOp VBinLt (node 236989) (RV.lit 32 32)) (node 236989) (RV.lit 32 32)).
Lemma reduced d st n : 0<=n<32 -> ev d st (node 236989) = value 5 n ->
 ev d st (RV.resize 32 shifted) = value 32 (2^n).
Proof.
 intros B A. unfold ev,shifted,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in A. rewrite A.
 replace n with (Z.of_nat (Z.to_nat n)) by lia.
 assert (U:(Z.to_nat n<32)%nat) by lia. revert U. generalize (Z.to_nat n). intros k K.
 do 32 (destruct k;[reflexivity|]);lia.
Qed.
Lemma decode d st : observed d st -> word st 165934=2^word st 236989.
Proof.
 intro H. destruct (PhysicalPc.get d st H 236989 5 849 1017 ltac:(vm_compute;auto)) as [B M].
 exact (Stq.result d st H (Stq.Pin 165934 14 707) 32 shifted _ ltac:(vm_compute;reflexivity)
   (compute _ _ H 165934 32 14 707 shifted _ ltac:(vm_compute;reflexivity) (reduced _ _ _ B M))).
Qed.

Definition label st := word st 236989.
Definition younger st n x :=
 0<=x<Done.count st /\ RobProgress.address st x=Z.of_nat n /\ RobRecover.offset st<x.
Definition marked st n bits := flag st 57664=true ->
 forall x, younger st n x -> Z.testbit bits (label st)=true.
Lemma retain d st n bits : observed d st -> marked st n bits ->
 (flag st 236994=true -> Z.land bits (word st 165934)=0) ->
 NpcDeepLifeWait.survives st n.
Proof.
 intros H M C Y x X A. destruct (Z.le_gt_cases x (RobRecover.offset st));[assumption|exfalso].
 destruct (flag st 236994) eqn:F;[|rewrite (RobOccupancy.ordinary _ _ H F) in Y;discriminate].
 specialize (C eq_refl). rewrite (decode _ _ H) in C.
 apply (f_equal (fun z=>Z.testbit z (label st))) in C. cbn beta in C.
 specialize (M Y x ltac:(unfold younger;split;[exact X|split;[exact A|lia]])).
 pose proof (proj1 (PhysicalPc.get d st H 236989 5 849 1017 ltac:(vm_compute;auto))) as B.
 unfold label in *. rewrite Z.land_spec,Z.bits_0,Z.pow2_bits_true,M in C by lia. discriminate.
Qed.
End NpcDeepMaskBase.
