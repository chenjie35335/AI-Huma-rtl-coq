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
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRobMask HumaDutWbRobRest HumaDutWbRobStep HumaDutWbRobKeep HumaDutWbRobEdge.
From Huma Require Import HumaDutWbRobLanes.
From Huma Require Import HumaDutWbRobLoadRows HumaDutWbRobLoadFire HumaDutWbRobCapture HumaDutWbRobPending HumaDutWbRobSelect HumaDutWbRob HumaDutRobDoneIndex.
Module WbRobFall.
Import WbRob WbRobMask WbRobStep WbRobRest WbRobKeep WbRobLoadFire.
Local Notation net := (row_at cells).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma reverse l u n :
  WbRobRest.path net l u -> atwidth l 7 ->
  WbRobLanes.checked net n u -> (n<128)%nat ->
  done st (out (port u)) -> done st l \/ claims st n.
Proof.
  intros (T & M & D & F & O) R C N Done.
  pose proof (width_of _ _ _ O) as U.
  destruct (joined _ _ H _ _ _ (mask_value _ _ H _ _ _ M R D) F) as [y [Y K]].
  pose proof (tap_bit d st H _ _ _ T) as B.
  destruct (LoadLogic.mux d st H _ _ _ 7 _ _ _ _ _ _ O ltac:(lia) B Y
    (PhysicalPc.get _ _ H _ _ _ _ R)) as [_ V].
  change (rd d st (id (out (port u))) = value 7
    (if flag st (id (change_en u)) then y else word st (id l))) in V.
  rewrite (proj1 (typed d st H _ _ _ _ U)) in V.
  unfold done in Done. cbn [pending] in Done. unfold word at 1 in Done. rewrite V in Done.
  destruct (flag st (id (change_en u))) eqn:E;[|left;exact Done].
  change (Z.testbit (bitSlice y 4 7) 0 = false) in Done. rewrite K,Z.land_spec in Done.
  destruct (proj1 (andb_false_iff _ _) Done) as [A|A]; [left;exact A|right;exact (fired d st H _ _ C N E A)].
Qed.
Lemma suffix_rev n l us z :
  later net l us z -> atwidth l 7 -> (n<128)%nat ->
  (forall u, In u us -> WbRobLanes.checked net n u) ->
  done st z -> done st l \/ claims st n.
Proof.
  revert l. induction us as [|u us IH];[intros l -> _ _ _ D;now left|].
  intros l [P Q] R N C E.
  destruct (IH _ Q (width_of _ _ _ (proj2 (proj2 (proj2 (proj2 P))))) N
    (fun v I => C _ (or_intror I)) E) as [A|A];[|now right].
  exact (reverse l u n P R (C u (or_introl eq_refl)) N A).
Qed.
Definition int_hit n := exists w l r, In (w,(l,r)) mapping /\ enabled st w = true /\ rob_idx st w = Z.of_nat n.
Lemma winner n : (n<128)%nat -> WbRobPending.any_hit st n = true -> int_hit n.
Proof.
  intros N A. apply existsb_exists in A. destruct A as [w [I F]]. apply in_rev in I.
  assert (M:exists l r, In (w,(l,r)) mapping).
  { assert (Z: map fst mapping = winners) by reflexivity.
    rewrite <- Z in I. apply in_map_iff in I. destruct I as [[q [l r]] [<- X]]. exists l,r. exact X. }
  destruct M as [l [r M]]. exists w,l,r. split;[exact M|].
  unfold sel,index in F. rewrite (WbRobSelect.exact_row d st w l r (Z.of_nat n) H M ltac:(lia)) in F.
  now rewrite andb_true_iff,Z.eqb_eq in F.
Qed.
End Circuit.
Theorem step start env snapshots j n :
  DutTrace.legal start env snapshots (S j) -> (n<128)%nat ->
  let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
  flag st PhysicalGuard.running = true -> WbRobEdge.replaced st n = false ->
  Z.testbit (RobIndex.phy_pending st n) 0 = true -> WbRobEdge.ready after n ->
  int_hit st n \/ claims st n.
Proof.
  intros L N st after R U P Q.
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  pose proof (WbRobEdge.physical n N) as V.
  pose proof (WbRobCapture.outcome _ _ _ _ _ _ L V) as E.
  cbv zeta in E. fold st after in E. unfold WbRobEdge.replaced in U.
  unfold WbRobEdge.ready in Q. rewrite E,R,U in Q.
  destruct V as (A & T & D & _).
  destruct (suffix_rev d st H n _ _ _ D T N (fun u => WbRobLoadRows.member n u N) Q)
    as [F|F];[|now right].
  left. apply (winner d st H _ N). unfold done in F. rewrite <- A in F.
  change (Z.testbit (WbRobPending.residual st n) 0 = false) in F.
  rewrite (WbRobPending.exact_mask d st H _ N) in F.
  destruct (WbRobPending.any_hit st n);[reflexivity|congruence].
Qed.
End WbRobFall.
