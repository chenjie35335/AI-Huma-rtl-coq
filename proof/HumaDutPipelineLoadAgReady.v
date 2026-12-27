From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.

From Huma Require Import HumaDutLdOwnerRead.

From Huma Require Import HumaDutExLoadQueue.
From Huma Require Import HumaDutNpcDeepLdMask.

Module PipelineLoadAgReady.
From Huma Require Import HumaDutNpcDeepLdResponse.

From Huma Require Import HumaDutExLoadOrigin HumaDutExLoadAgIssue HumaDutExLoadResolve
 HumaDutExLoadLast HumaDutExLoadObserver HumaDutNpcDeepLdIqLsuClean HumaDutLdOwnerRead.
Import ExLoadOrigin ExLoadResolve ExLoadAgIssue.
Local Opaque branches.
Lemma sent start env snapshots k q b :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in
  ExLoadLast.issued st q b ->
  NpcDeepLdResponse.returning st (slot st b)=true.
Proof.
  intros L st [_ [p [V W]]].
  destruct (ExLoadOrigin.included _ _ _ _ _ V) as [x [N [G Q]]].
  destruct (pick_branch x p b N W) as [z [B K]].
  destruct K as [A [D [U [i [f [rr [t E]]]]]]].
  cbn [fst snd] in A,U,E. rewrite W in U.
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (ExLoadOrigin.selected d st _ _ _ _ _ _ H E G) as Y.
  unfold slot. rewrite U. change (NpcDeepLdResponse.returning st (index st (ExLoadObserver.history (snd z)))=true). rewrite (proj1 (Forall_forall _ _) (mapped st) _ B).
  destruct z as [[c e] z]. pose proof (in_combine_l _ _ _ _ B) as M.
 destruct (NpcDeepLdIqLsuClean.connected _ _ M) as [[r [I [G0 T]]] _].
 pose proof (in_combine_r _ _ _ _ M) as J.
 pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) NpcDeepLdMask.check r I) e J) as X.
 unfold NpcDeepLdMask.linked in X. unfold LdOwnerRead.linked in T. rewrite T,Z.eqb_refl in X.
 apply existsb_exists in X as (u&L0&T0).
 unfold NpcDeepLdMask.compatible in T0. rewrite !andb_true_iff,!Z.eqb_eq in T0. destruct T0 as [[[AA BB] CC] DD].
 pose proof (NpcDeepLdResponse.route _ _ H u L0 ltac:(rewrite AA,<-G0;exact Y)) as K.
 unfold ExLoadQueue.address in K. rewrite BB,CC,DD in K. exact K.
Qed.
End PipelineLoadAgReady.
