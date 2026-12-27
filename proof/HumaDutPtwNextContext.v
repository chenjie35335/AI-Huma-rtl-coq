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
From Huma Require Import HumaDutPtwNextInflight HumaDutPtwNextOwner.
Import PtwInflight.
From Huma Require Import HumaDutPtwNextTags.
Import PtwTags.
From Huma Require Import HumaDutPtwNextStable.
Module PtwContext.

Definition primary st := (root st*1024+vpn st/1024)*4.
Definition secondary st := (page_of (saved_raw st)*1024+vpn st mod 1024)*4.
Definition agreement st q a :=
  (q=2 -> a=primary st) /\
  (lower q -> saved_addr st=primary st) /\
  (q=4 -> a=secondary st).
Definition at_start st := agreement st (state st) (grant_addr st).
Definition phased st := agreement st (phase st) (event_addr st).

Lemma phase_step start env snaps j :
  DutTrace.legal start env snaps (S j) ->
  let st:=fst (snaps (S j)) in at_start st -> phased st.
Proof.
  intros L st [A [B C]].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (begin_cycle _ _ H) as S0.
  destruct (transaction _ _ _ _ L) as (_ & _ & _ & P & Q).
  pose proof (granted _ _ _ _ L) as V. cbv zeta in V. fold st in S0,P,Q,V.
  unfold phased,agreement. rewrite V. unfold phase.
  destruct (grant st) eqn:G.
  - pose proof (proj1 (memory_route _ _ _ _ L G)) as I. unfold issue in I. fold st in I.
    rewrite I,P. rewrite P,Q in I. apply orb_true_iff in I.
    destruct I as [One|Three]; apply Z.eqb_eq in One || apply Z.eqb_eq in Three.
    + rewrite One. split;[reflexivity|]. unfold lower;cbn;lia.
    + rewrite Three. split;[discriminate|]. split;[|reflexivity].
      intros _. rewrite S0 in Three. destruct (start_walk st);[discriminate|]. apply B. left;assumption.
  - rewrite S0. destruct (start_walk st); [unfold lower;cbn;lia|exact (conj A (conj B C))].
Qed.

Lemma persist start env snaps j :
  DutTrace.legal start env snaps (S (S j)) ->
  let st:=fst (snaps (S j)) in let after:=fst (snaps (S (S j))) in
  phased st -> at_start after.
Proof.
  intros L st after [A [B C]]. unfold at_start,agreement.
  destruct (Z.eq_dec (state after) 0) as [Z0|W]; [unfold lower;lia|].
  destruct (continuing _ _ _ _ L W) as [En _].
  destruct (PtwStable.stable _ _ _ _ L W) as [V R].
  pose proof (proj1 (PtwFsm.step _ _ _ _ L)) as S0.
  destruct (PtwReg.step _ _ _ _ L) as (_ & X & Y & Z0).
  rewrite En in S0,X,Y,Z0. fold st after in S0,X,Y,Z0,V,R.
  pose proof (DutEdge.previous _ _ _ _ L) as Prev.
  pose proof (proj1 (PtwNext.on_trace _ _ _ _ Prev)) as D. fold st in D. fold (descend st) in D.
  assert (P:primary after=primary st) by (unfold primary;rewrite V,R;reflexivity).
  rewrite P,S0,Z0. split; [intro T;apply A;exact (stored _ _ (or_introl eq_refl) T)|].
  split.
  - intro Q. rewrite Y. destruct (descend st) eqn:G.
    + apply A. destruct (transaction _ _ _ _ Prev) as (_ & Top & _). fold st in Top.
      unfold descend in G. rewrite Top, !andb_true_iff in G. apply Z.eqb_eq. tauto.
    + apply B. destruct (lower_step _ Q) as [F|F];congruence.
  - intro T. pose proof (continued _ T) as F. rewrite F in D.
    unfold secondary. rewrite V,X,<-D. exact (C (stored _ _ (or_intror eq_refl) T)).
Qed.

Theorem invariant start env snaps j :
  DutTrace.legal start env snaps (S j) ->
  phased (fst (snaps (S j))).
Proof.
  induction j as [|j IH];intro L;apply (phase_step _ _ _ _ L).
  - pose proof (proj1 (PtwFsm.step _ _ _ _ L)) as T.
    destruct L as (m & ins & outs & rows & M & I & P & E & _ & [_ Reset] & _).
    assert (R:flag (env 0%nat) reset_n_id=false) by (unfold flag,word;rewrite Reset;reflexivity).
    unfold at_start,agreement,lower. rewrite T,R. lia.
  - exact (persist _ _ _ _ L (IH (DutEdge.previous _ _ _ _ L))).
Qed.
End PtwContext.
