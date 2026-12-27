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
From Huma Require Import HumaDutWbRobCommit HumaDutWbRobValue.
Module WbRobReply.
Import WbRob WbRobEdge WbRobRetained WbRobCommit.
Lemma registered start env snapshots j w l r a :
  DutTrace.legal start env snapshots (S j) ->
  In (w,(l,r)) mapping ->
  Arb.hit (fst (snapshots (S j))) a (fst l) = ArbResults.hit (fst (snapshots j)) a l r.
Proof.
  intros L M.
  destruct (wiring _ _ _ M) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [X _] & K & FF & Fields).
  destruct (DutEdge.at_edge _ _ _ _ L) as [e [G U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [A B]]].
  destruct (B _ _ _ Retire.reset_row) as [z [Z V]]. destruct (bool1 z Z) as [b ->].
  set (st := fst (snapshots j)).
  assert (I : rd d st 2 = value 1 (Z.b2z b)) by exact (eq_trans (A _ _ _ Retire.reset_row) V).
  assert (R : flag st PhysicalGuard.running = b).
  { destruct (Retire.reset_path _ _ b H I) as [_ F].
    fold st in F. unfold flag,word. rewrite F. destruct b;reflexivity. }
  rewrite <- R in I.
  rewrite (proj1 (ArbLatch.sample _ _ _ G U a _ FF)). fold st. rewrite (proj1 (ArbVectors.route d st H I a _ Fields)).
  unfold ArbVectors.hit,ArbResults.hit,ArbVectors.tag,ArbVectors.fetch.
  rewrite (ArbSources.request d st _ _ H K),X.
  destruct (flag st PhysicalGuard.running);reflexivity.
Qed.
Lemma compatible_write st a y :
  flag st PhysicalGuard.running = true -> Arb.write st a = Some y -> compatible st a y.
Proof.
  unfold Arb.write. intros R W. rewrite R in W. destruct (existsb (Arb.hit st a) ports);[|discriminate].
  inversion W;subst. intros c I H.
  pose proof (contains st a c ports I) as E. unfold Arb.term in E. rewrite H in E.
  now rewrite Z.lor_comm.
Qed.
Lemma returns start env snapshots j a y :
  DutTrace.legal start env snapshots (S j) -> a<>0 ->
  flag (fst (snapshots (S j))) PhysicalGuard.running = true ->
  (forall x, In x (ArbResults.results (fst (snapshots j)) a) -> x = y) ->
  Arb.write (fst (snapshots (S j))) a = None \/ Arb.write (fst (snapshots (S j))) a = Some y.
Proof.
  intros L NZ R A. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  rewrite (ArbIssue.on_trace _ _ _ _ _ L NZ),R.
  destruct (ArbResults.results (fst (snapshots j)) a) as [|z zs] eqn:E.
  - left. apply ArbProducer.silent. exact (proj2 (ArbResults.quiet _ _ _ H) E).
  - right. apply ArbProducer.produced. apply (proj2 (ArbResults.agree d _ _ _ H)).
    rewrite E. split;[discriminate|exact A].
Qed.
End WbRobReply.
