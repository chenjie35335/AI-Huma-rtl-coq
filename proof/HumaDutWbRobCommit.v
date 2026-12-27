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
From Huma Require Import HumaDutWbRob HumaDutWbRobEdge HumaDutRobDoneIndex
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutRobDoneCursor HumaDutRobDoneBase HumaDutPriority
 HumaDutSqNextFields HumaDutSqNextEntries.
From Huma Require Import HumaDutWbRobRetained HumaDutWbRobTagTrace.
From Huma Require Import HumaDutWbRobHistory HumaDutArbWriter HumaDutArbHistory.
Module WbRobCommit.
Import WbRob WbRobEdge WbRobRetained.
Lemma suffix {A} (n:nat) (xs:list A) a : In a (skipn n xs) -> In a xs.
Proof.
  intro M. rewrite <- (firstn_skipn n xs). apply in_or_app. now right.
Qed.
Lemma included w l r : In (w,(l,r)) mapping -> In (fst l) Arb.ports.
Proof.
  intros M. unfold mapping in M.
  pose proof (suffix _ _ _ (in_combine_r _ _ _ _ M)) as C.
  destruct l as [p q]. pose proof (in_combine_l _ _ _ _ C) as P.
  unfold ArbIssue.lanes in P.
  exact (suffix _ _ _ (in_combine_l _ _ _ _ P)).
Qed.
Definition compatible st a y := forall c, In c Arb.ports -> Arb.hit st a c = true ->
  Z.lor (word st (id (Arb.payload c))) y = y.
Lemma merged st a y cs :
  (forall c, In c cs -> Arb.hit st a c = true -> Z.lor (word st (id (Arb.payload c))) y = y) ->
  Z.lor (Arb.merge st a cs) y = y.
Proof.
  induction cs as [|c cs IH]; intro A; [reflexivity|].
  change (Z.lor (Z.lor (Arb.term st a c) (Arb.merge st a cs)) y = y).
  rewrite <- Z.lor_assoc, (IH (fun c H => A c (or_intror H))).
  unfold Arb.term. destruct (Arb.hit st a c) eqn:E; [apply A;[left;reflexivity|exact E]|reflexivity].
Qed.
Lemma contains st a c cs :
  In c cs -> Z.lor (Arb.merge st a cs) (Arb.term st a c) = Arb.merge st a cs.
Proof.
  induction cs as [|b cs IH]; [contradiction|]. intros [<-|H].
  - change (Z.lor (Z.lor (Arb.term st a b) (Arb.merge st a cs)) (Arb.term st a b) =
      Z.lor (Arb.term st a b) (Arb.merge st a cs)).
    rewrite (Z.lor_comm (Z.lor _ _)),Z.lor_assoc,Z.lor_diag. reflexivity.
  - change (Z.lor (Z.lor (Arb.term st a b) (Arb.merge st a cs)) (Arb.term st a c) =
      Z.lor (Arb.term st a b) (Arb.merge st a cs)).
    now rewrite <-Z.lor_assoc,IH.
Qed.
Lemma latched st a c y :
  flag st PhysicalGuard.running = true -> In c Arb.ports -> Arb.hit st a c = true ->
  word st (id (Arb.payload c)) = y -> compatible st a y -> Arb.write st a = Some y.
Proof.
  intros R I H <- C.
  assert (B:existsb (Arb.hit st a) ports = true) by (apply existsb_exists;exists c;auto).
  pose proof (contains st a c ports I) as E. unfold Arb.term in E. rewrite H in E.
  unfold Arb.write. rewrite R,B. f_equal. exact (eq_trans (eq_sym E) (merged _ _ _ ports C)).
Qed.
Lemma running start env snapshots k :
  DutTrace.legal start env snapshots k -> DutTrace.signal (env k) reset_n_id 1 1 ->
  flag (fst (snapshots k)) PhysicalGuard.running = true.
Proof.
  intros L [_ T]. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A D]]].
  pose proof (proj2 (Retire.reset_path _ _ true H (eq_trans (A _ _ _ Retire.reset_row) T))) as F.
  unfold flag,word. rewrite F. reflexivity.
Qed.
Definition remains (snapshots:nat->IFF) j k a y :=
  forall p, (j<p<=k)%nat ->
    Arb.write (fst (snapshots p)) a = None \/ Arb.write (fst (snapshots p)) a = Some y.
Lemma keep start env snapshots j k a y :
  DutTrace.legal start env snapshots k -> (j<=k)%nat -> a<>0 ->
  Arb.write (fst (snapshots j)) a = Some y -> remains snapshots j k a y ->
  ArbHistory.last snapshots a k y.
Proof.
  induction k as [|k IH]; intros L J NZ W P.
  - exists j. split;[exact J|]. split;[rewrite <- (ArbHistory.observed_event _ _ _ _ _ (prefix _ _ _ _ _ L J) NZ);assumption|intros;lia].
  - apply ArbHistory.last_succ. rewrite <- (ArbHistory.observed_event _ _ _ _ _ L NZ).
    destruct (Nat.eq_dec j (S k)) as [->|D];[now left|].
    destruct (P (S k) ltac:(lia)) as [A|A];[right|now left].
    split;[exact A|]. apply (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) NZ W).
    intros p B. apply P. lia.
Qed.
End WbRobCommit.
