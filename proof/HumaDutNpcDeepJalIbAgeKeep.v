From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutRetire.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc.
Import Bus ReadZero.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutMatchFtqLogic.

Import MatchFtqBus.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

Import ReadZero.

From Huma Require Import HumaDutMatchFront HumaDutMatchDecodeBus.
Import MatchFront.
From Huma Require Import HumaDutReclaim.

Import MatchDecodeBus.
From Huma Require Import HumaDutMatchReplay.

From Huma Require Import HumaDutRobDonePhysical.

From Huma Require Import HumaDutNpcDeepJalIbAgeMark HumaDutNpcDeepJalIbAgeField HumaDutSqNextFields
 HumaDutWbRobEdge HumaDutRobDoneRecovery.
Module NpcDeepJalIbAgeKeep.
Import NpcDeepJalIbAgeField NpcDeepJalIbAgeMark.
Definition end_flag st n:=Z.testbit (RobPhysical.entry st n) 75.
Lemma read d st n:observed d st -> (n<128)%nat ->
 end_flag st n=(word st (key n Last)=?1).
Proof.
 intros H N. unfold end_flag. rewrite <-Reclaim.extract by lia.
 rewrite <- (SqNextFields.read d st H (n mod 8) (n/8) 75 (key n Last) 1
    ltac:(apply Nat.mod_upper_bound;lia) ltac:(apply Nat.div_lt_upper_bound;lia) ltac:(reflexivity)).
 reflexivity.
Qed.
Lemma field d st n:observed d st -> (n<128)%nat -> flag st (id (mark n))=false ->
 word st (id (gate n))=word st (key n Last).
Proof.
 intros H N X. destruct (pins _ N) as (_&B&C).
 destruct (at_n O WbRobEdge.tails n _ Last NpcDeepJalIbAgeField.checked
  (nth_error_nth' WbRobEdge.tails WbRobEdge.dummy N)) as [_ R].
 rewrite Nat.add_0_l in R.
 assert (P:ReadZero.atwidth (pin n Last) 1) by (unfold ReadZero.atwidth,Frame.located;rewrite R;auto).
 pose proof (tap_bit d st H _ _ _ (ReadZero.width_of _ _ _ B)) as Q. rewrite X in Q.
 rewrite <-pin_id.
 exact (MatchFtqBus.same d st _ 1 _ (LoadLogic.mux d st H _ _ _ 1 _ (RV.lit 1 1) _ false 1 _ C
   ltac:(lia) Q ltac:(split;[lia|reflexivity]) (PhysicalPc.get d st H _ 1 _ _ P))).
Qed.
Lemma keep init env s j n: DutTrace.legal init env s (S j) -> (n<128)%nat ->
 powered (env j)=true -> WbRobEdge.replaced (cycle s j) n=false ->
 (flag (cycle s j) 57664=true -> RobRecover.redirect (cycle s j)<>Z.of_nat n) ->
 end_flag (cycle s (S j)) n=end_flag (cycle s j) n.
Proof.
 intros L N P X B.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H W]].
 destruct (Frame.at_edge _ _ _ _ L) as [e Y].
 unfold cycle,MatchReplay.at_cycle in *. rewrite (read e _ n Y N),(read d _ n H N),(sample _ _ _ _ n L N).
 rewrite P in W. destruct (Retire.reset_path _ _ true H W) as [_ Q].
 assert (F:flag (cycle s j) PhysicalGuard.running=true) by (unfold flag,word,cycle,MatchReplay.at_cycle;rewrite Q;reflexivity).
 unfold cycle,MatchReplay.at_cycle in F. rewrite F,X,(field d _ _ H N);[reflexivity|].
 rewrite (marked _ _ _ H N). destruct (flag _ 57664);[apply Z.eqb_neq;apply B;reflexivity|reflexivity].
Qed.
End NpcDeepJalIbAgeKeep.
