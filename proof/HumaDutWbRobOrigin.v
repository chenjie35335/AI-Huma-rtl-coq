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
From Huma Require Import HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobRetained HumaDutWbRobAlloc
 HumaDutMatchTree HumaDutMatchDispatch HumaDutMatchMux HumaDutMatchRoutes HumaDutMatchLatch
 HumaDutMatchPath HumaDutStqWrite HumaDutCapture.
From Huma Require Import HumaDutWbRobDispatch.
Module WbRobOrigin.
Import WbRobRest WbRobRetained WbRobAlloc WbRobDispatch MatchDispatch MatchMux.
Lemma bank n : (n<128)%nat ->
  id (fresh (WbRobEdge.entry n)) = MatchPath.headbank (MatchPath.route n) /\
  In (MatchPath.route n) MatchRoutes.banks.
Proof.
  intros N. split.
  - assert (M:map (fun t => id (fresh t)) WbRobEdge.tails =
          map (fun n => MatchPath.headbank (MatchPath.route n)) (seq 0 128)) by (vm_compute;reflexivity).
    pose proof (nth_error_map (fun t => id (fresh t)) n WbRobEdge.tails) as T.
    rewrite (nth_error_nth' WbRobEdge.tails WbRobEdge.dummy N),M,nth_error_map,nth_error_seq in T by lia.
    rewrite (proj2 (Nat.ltb_lt _ _) N) in T. symmetry. exact (f_equal (fun v => match v with Some x => x | None => 0 end) T).
  - unfold MatchPath.route. apply nth_In. change (n mod 8 < 8)%nat. apply Nat.mod_upper_bound;lia.
Qed.
Definition tag st r := StqWrite.cut (word st (MatchLatch.source r)) 161 7.
Definition choice st n := chosen st (MatchPath.route n).
Lemma incoming_tag start env snapshots j n :
  DutTrace.legal start env snapshots (S j) -> (n<128)%nat ->
  let now := fst (snapshots (S j)) in let before := fst (snapshots j) in
  incoming now n = match choice now n with Some r => tag before r | None => 0 end.
Proof.
  intros L N now before. destruct (bank _ N) as [A I].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (proj1 (Forall_forall _ _) MatchRoutes.all _ I) as [V P].
  change (StqWrite.cut (word now (id (fresh (WbRobEdge.entry n)))) 95 7 = match choice now n with Some r => tag before r | None => 0 end).
  unfold choice. rewrite A. destruct (MatchPath.route n) as [|b tail];[discriminate P|].
  cbn [MatchPath.headbank]. rewrite (WbRobDispatch.read d now _ _ H V P).
  destruct (chosen now (b::tail)) as [r|] eqn:E; [|reflexivity].
  pose proof (MatchMux.selected now _ _ E) as T. rewrite P in T.
  apply in_rev in T.
  destruct (DutEdge.at_edge _ _ _ _ L) as [e [G U]].
  exact (Capture.capture _ _ _ G U _ _ _ (proj1 (Forall_forall _ _) latch r T)).
Qed.
End WbRobOrigin.
