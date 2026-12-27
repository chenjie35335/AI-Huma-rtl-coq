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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require Import HumaDutPtwNextControl.
Import PtwControl.
From Huma Require Import HumaDutPtwNextFlush.
Import PtwFlush.
From Huma Require Import HumaDutPtwNextInflight HumaDutPtwNextValid.
Module PipelineFetchPending.
Definition pending:=Path (L 271563 874 311) (L 328550 808 963) (L 328547 808 808)
 (L 381130 8 534) (L 328546 808 523) (L 177439 808 234).
Lemma circuit:connected pending 1.
Proof. vm_compute;repeat split. Qed.
Lemma step start env snaps j:
 DutTrace.legal start env snaps (S j) ->
 let st:=fst(snaps j) in
 flag (fst(snaps(S j))) 271563=flag (env j) reset_n_id &&
 (negb (cancelled st itlb) && (flag st 177430 && negb (picked st itlb))).
Proof.
 intros L st. apply (stored_bit _ _ _ _ pending _ L circuit).
 intros d H U. fold st in H,U.
 pose proof (invert _ _ H 177437 807 433 (tap_expr 1 (PtwInflight.sel itlb)) _
   ltac:(vm_compute;reflexivity) (RobFlags.bit_at _ _ H (PtwInflight.sel itlb)
   ltac:(vm_compute;repeat constructor;discriminate))) as N.
 pose proof (land _ _ H 177438 808 75 (node 177430) (node 177437) _ _
   ltac:(vm_compute;reflexivity) (tap_bit _ _ H 177430 400 30 ltac:(vm_compute;auto)) N) as P.
 exact (gate_drop _ _ H 177439 808 234 160127 177438 _ _ ltac:(vm_compute;reflexivity)
  (tap_bit _ _ H 160127 96 136 ltac:(vm_compute;auto)) P).
Qed.
Lemma origin start env snaps j:
 DutTrace.legal start env snaps (S j) ->
 let st:=fst(snaps(S j)) in
 push st itlb=true -> flag st 271560=true \/ picked st itlb=true.
Proof.
 intros L st P. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]]. fold st in H,U.
 rewrite (PtwPublish.dispatch _ _ H U itlb (or_intror eq_refl)) in P.
 unfold authorized in P. apply andb_true_iff in P as [A O].
 assert (I:owner_i st=true) by (destruct (owner_i st);[reflexivity|discriminate]).
 destruct (start_walk st) eqn:S0.
 - right. pose proof (PtwControl.selected _ _ H) as Q. rewrite I,S0 in Q. exact Q.
 - left. assert (W:state st<>0).
   { intro Z0. pose proof (begin_cycle _ _ H) as B. rewrite S0,Z0 in B.
     pose proof (proj1 (transaction _ _ _ _ L)) as T. fold st in T. rewrite T in A.
     unfold active,phase in A. rewrite B in A. destruct (grant st),(valid st);discriminate. }
   pose proof (PtwInflight.invariant _ _ _ _ L W) as F. fold st in F.
   unfold PtwInflight.at_client in F. rewrite I in F. exact F.
Qed.
End PipelineFetchPending.
