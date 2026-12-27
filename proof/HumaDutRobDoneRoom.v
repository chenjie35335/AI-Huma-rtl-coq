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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneTally HumaDutRobDoneFree HumaDutRobDoneOffers
 HumaDutRobDoneOccupancy HumaDutWbBase.
Module RobRoom.
Import RobTally RobFree.
Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Lemma branch : 1<=word st 58833<=128.
Proof.
  destruct (good_tap d st H 7 (Tap 58832 7 None 10 1214) ltac:(lia)
    ltac:(vm_compute;auto)) as [X A].
  pose proof (join_value d st 1 7 (RV.lit 1 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl A) as R.
  rewrite (joined 1 7 0 _ ltac:(lia) ltac:(lia) ltac:(lia) X),Z.mul_0_l,Z.add_0_l in R.
  change (0<=word st 58832<128) in X.
  assert (V:rd d st 58833 = value 8 (word st 58832+1)).
  { apply (compute _ _ H 58833 8 42 138
      (VExprBinOp VBinAdd (join 8 7 (RV.lit 1 0) (node 58832)) (RV.lit 8 1))
      _ ltac:(vm_compute;reflexivity)).
    change (ev d st (join 8 7 (RV.lit 1 0) (node 58832)) = value 8 (word st 58832)) in R.
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in R. rewrite R.
    change (value 8 (Z.land (((word st 58832 mod 2^8 + 1) mod 2^8) mod 2^8) (Z.ones 8))
      = value 8 (word st 58832+1)).
    rewrite Z.land_ones, !Z.mod_mod, (Z.mod_small (word st 58832) _),
      (Z.mod_small (word st 58832+1) _) by lia. reflexivity. }
  unfold word. rewrite (WbBase.observed_pin _ _ _ _ _ V).
  change (1<=word st 58832+1<=128). lia.
Qed.
Lemma tally_bound n : (n<=8)%nat ->
  tally (take st) n <= tally (offer st) n /\
  tally (take st) n <= free st /\
  (flag st 236994=true -> tally (take st) n = 0).
Proof.
  induction n as [|n IH];intro I.
  - cbn [tally]. pose proof (Z.mod_pos_bound (128-Done.count st) 256 ltac:(lia)).
    unfold free. lia.
  - destruct (IH ltac:(lia)) as [A [B C]]. cbn [tally].
    destruct (take st n) eqn:T.
    + destruct (RobOffers.eligible _ _ H n I T) as [[X Y] F].
      apply Z.ltb_lt in F. rewrite X. cbn [Z.b2z]. split; [lia|]. split;[lia|congruence].
    + destruct (offer st n); cbn [Z.b2z]; rewrite Z.add_0_r; split; [lia|auto|lia|auto].
Qed.
Theorem bounded : 0<=RobOccupancy.incoming st<=8 /\ RobOccupancy.incoming st<=free st /\
  (flag st 236994=true -> RobOccupancy.incoming st=0).
Proof.
  rewrite (RobTally.incoming _ _ H). split; [exact (range _ _)|].
  exact (proj2 (tally_bound 8 ltac:(lia))).
Qed.
Lemma recovered : flag st 57664=true -> RobOccupancy.incoming st=0.
Proof.
  intro T. apply (proj2 (proj2 bounded)).
  destruct (flag st 236994) eqn:F;[reflexivity|].
  rewrite (RobOccupancy.ordinary d st H F) in T. discriminate.
Qed.
End Circuit.
End RobRoom.
