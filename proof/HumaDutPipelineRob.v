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
From Huma Require Import HumaDutLoadCore HumaDutEdge HumaDutGprOrigin HumaDutMatchRoutes HumaDutMatchDispatch HumaDutMatchMux
 HumaDutWbRobOrigin HumaDutMatchPath HumaDutMatchDecodeBus HumaDutWbRobEdge.
Module PipelineRob.
Import Bus LoadLogic GprOrigin MatchDecodeBus.
Theorem row start env s j n (obey:Z->Prop) (Z0:obey 0)
 (sent:forall k i,DutTrace.legal start env s k -> (i<8)%nat ->
    obey (word (fst (s k)) (in_key i))) :
 DutTrace.legal start env s j -> obey (replay s j n).
Proof.
  pose proof Z0 as Z.
  induction j as [|j IH];intro L;[exact Z|]. destruct j as [|t];[exact Z|].
  cbn [replay]. destruct (flag _ _);[|exact Z].
  pose proof (DutEdge.previous _ _ _ _ L) as P.
  destruct (WbRobEdge.replaced _ _);[|exact (IH P)].
  unfold packet_at,WbRobOrigin.choice.
  destruct (MatchMux.chosen _ _) as [r|] eqn:E;[|exact Z].
  assert (R:In (MatchPath.route n) MatchRoutes.banks).
  { unfold MatchPath.route. apply nth_In. change (n mod 8 < 8)%nat. apply Nat.mod_upper_bound;lia. }
  pose proof (MatchMux.selected _ _ _ E) as A.
  rewrite (proj2 (proj1 (Forall_forall _ _) MatchRoutes.all _ R)) in A.
  apply (proj2 (in_rev _ _)) in A.
  destruct (In_nth _ _ MatchDispatch.lane0 A) as [i [I X]]. subst r.
  exact (sent _ i (DutEdge.previous _ _ _ _ P) I).
Qed.
End PipelineRob.
