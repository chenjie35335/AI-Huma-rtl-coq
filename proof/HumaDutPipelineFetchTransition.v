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
From Huma Require Import HumaDutPipelineFetchPending HumaDutPipelineFetchPicked.
From Huma Require Import HumaDutPipelineFetchOccupancy.
Import PipelineFetchOccupancy.
Module PipelineFetchTransition.
Lemma equations init env s j: DutTrace.legal init env s (S j) ->
 let st:=fst(s j) in let a:=fst(s(S j)) in
 let en:=flag (env j) reset_n_id in let ok:=negb (cancelled st itlb) in
 flag a 271563=en && (ok && (flag st 177430 && negb (picked st itlb))) /\
 flag a 271560=en && (ok && ((flag st 271560 || picked st itlb) && negb (push st itlb))) /\
 flag a 271565=en && (ok && (push st itlb || (flag st 271565 && negb (released st itlb)))).
Proof.
 intros L st a en ok. split;[exact (PipelineFetchPending.step _ _ _ _ L)|].
 split.
 - exact (stored_bit _ _ _ _ _ (PtwInflight.inflight_d st PtwInflight.ii) L
    (proj1 (proj2 (proj2 PtwInflight.certified)))
    (fun d H _ => PtwInflight.equation d st _ H (proj2 PtwInflight.certified))).
 - pose proof (PtwValid.valid_update _ _ _ _ _ L (proj2 PtwValid.checked)) as V.
   change (PtwValid.ready a PtwValid.inst_c=if en then PtwValid.reserve st PtwValid.inst_c else false) in V.
   destruct en;exact V.
Qed.
Lemma step init env s j: DutTrace.legal init env s (S (S j)) ->
 let st:=fst(s(S j)) in let a:=fst(s(S(S j))) in
 unique st ->
 (flag st 160117=false -> flag st 160116=true -> flag st 271565=true) ->
 (flag st 160117=false -> busy st=true -> flag st 329871=false) ->
 unique a /\ (busy a=true -> flag (env(S j)) reset_n_id=true /\ flag st 160117=false /\
 (flag st 177429=true \/ (busy st=true /\ flag st 160116=false))).
Proof.
 intros L st a I C R.
 pose proof (DutEdge.previous _ _ _ _ L) as Prev.
 destruct (Stq.on_trace _ _ _ _ Prev) as [d [H U]]. fold st in H,U.
 destruct (wires _ _ H) as (T&V&Free&Cancel).
 destruct (equations _ _ _ _ L) as (P&F&B). fold st a in P,F,B.
 unfold unique,busy at 1. rewrite P,F,B,Free.
 destruct (flag (env (S j)) reset_n_id), (cancelled st itlb) eqn:K;
   cbn [andb negb orb];try (split;[reflexivity|discriminate]).
 specialize (Cancel eq_refl).
 pose proof (PipelineFetchPicked.pick _ _ H) as Pick.
 rewrite V,T in Pick. rewrite V,T.
 destruct (transfer _ _ _ _ _ _ _ I Pick (PipelineFetchPending.origin _ _ _ _ Prev) (C Cancel) (R Cancel)) as [X Y].
 split;[exact X|]. intro A. exact (conj eq_refl (conj Cancel (Y A))).
Qed.
End PipelineFetchTransition.
