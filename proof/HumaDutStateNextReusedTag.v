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
Local Open Scope Z_scope.
From Huma Require Import HumaDutExDivZero HumaDutExDivShape.
From Huma Require Import HumaDutResetZero.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
From Huma Require Import HumaDutResetEval HumaDutResetRows HumaDutInitialBoot HumaDutEdge HumaDutExDivTrace HumaDutLoadCore.
From Huma Require Import HumaDutPrf HumaDutDest HumaDutRobFlags HumaDutDestTrace HumaDutReclaim HumaDutRobDoneTally HumaDutRobDoneBase
 HumaDutMatchExtract HumaDutExLoadAgCheck HumaDutStq HumaDutSelect HumaDutPack.
From Huma Require Import HumaDutStateNextCount HumaDutMatchTree HumaDutStqWrite HumaDutPrfPort HumaDutReadZero.
From Huma Require Import HumaDutStateNextCounter HumaDutStateNextBalance.
From Huma Require Import HumaDutStateNextCounterPort HumaDutStateNextPushPayload HumaDutStateNextPushIndex HumaDutStateNextPushEvent.
Module StateNextReusedTag.
Import Frame NativeStore Select StateNextBalance StateNextPushIndex StateNextPushPayload RobTally.
Lemma pins i : (i<8)%nat ->
 StateNextBalance.plus i=Stq.id (StateNextCount.acc true i 7) /\ StateNextBalance.minus i=Stq.id (StateNextCount.acc false i 7).
Proof. do 8 (destruct i;[intro;split;reflexivity|]);lia. Qed.
Definition changes st u v:=tally (StateNextCount.ref st u v).
Theorem on_trace start env s k i : DutTrace.legal start env s k -> (i<8)%nat ->
 let st:=fst (s k) in let v:=released st i in
 (frees st i=true <->
 Reclaim.enabled st i=true /\ StateNextCounterPort.count st v + changes st true v (S i) = changes st false v (S i)).
Proof.
 intros L I st v. destruct (Stq.on_trace _ _ _ _ L) as [d [H R]].
 destruct (pins i I) as [X Y].
 fold st in H,R.
 rewrite (release_iff _ _ H _ I),X,Y,(StateNextCounterPort.read _ _ H _ R I),
 (StateNextCount.complete _ _ H true _ I),(StateNextCount.complete _ _ H false _ I).
 reflexivity.
Qed.
Lemma mono f n m:(n<=m)%nat -> tally f n<=tally f m.
Proof. induction 1;[lia|]. cbn [tally]. destruct (f m);cbn [Z.b2z];lia. Qed.
Lemma greater f n m:(n<=m)%nat -> tally f n<tally f m ->
 exists j,(n<=j<m)%nat /\ f j=true.
Proof.
 induction 1;[lia|]. cbn [tally]. destruct (f m) eqn:T.
 - intros _. exists m;split;[lia|auto].
 - cbn [Z.b2z]. intro A. destruct (IHle ltac:(lia)) as [j [J V]]. exists j;split;[lia|auto].
Qed.
(* A repeated release requires an intervening retirement naming that
   same physical register as its new destination, even for move elimination. *)
Theorem repeated start env s k i h v :
 DutTrace.legal start env s k -> (i<h<8)%nat ->
 let st:=fst (s k) in frees st i=true -> released st i=v -> frees st h=true -> released st h=v ->
 exists j,(i<j<=h)%nat /\ Reclaim.enabled st j=true /\ Prf.preg st j=v.
Proof.
 intros L I st A B C D.
 destruct (proj1 (on_trace _ _ _ _ i L ltac:(lia)) A) as [_ X].
 destruct (proj1 (on_trace _ _ _ _ h L ltac:(lia)) C) as [T Y].
 fold st in X,Y,T. rewrite B in X. rewrite D in Y.
 assert (F:StateNextCount.ref st false v h=true).
 { apply andb_true_iff;split;[exact T|apply Z.eqb_eq;exact D]. }
 unfold changes in X,Y. pose proof (mono (StateNextCount.ref st false v) (S i) h ltac:(lia)).
 assert (G:tally (StateNextCount.ref st true v) (S i)<tally (StateNextCount.ref st true v) (S h)).
 { change (StateNextCounterPort.count st v + tally (StateNextCount.ref st true v) (S h) =
   tally (StateNextCount.ref st false v) h + Z.b2z (StateNextCount.ref st false v h)) in Y.
   rewrite F in Y. cbn [Z.b2z] in Y. lia. }
 destruct (greater _ (S i) (S h) ltac:(lia) G) as [j [J P]]. exists j;split;[lia|].
 apply andb_true_iff in P as [K V]. split;[exact K|apply Z.eqb_eq in V;exact V].
Qed.
End StateNextReusedTag.
