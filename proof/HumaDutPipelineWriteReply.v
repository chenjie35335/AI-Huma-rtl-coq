From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExLoadAgSelect HumaDutStq.

From Huma Require Import HumaDutPipelineWriteDc HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval
 HumaDutNpcBankCheck.
Import NpcBankCheck NpcDeepLdEval.
From Huma Require Import HumaDutPipelineWriteEpoch HumaDutStqFastTypeQBHeldFeedback.
From Huma Require Import HumaDutPipelineWriteRsPins.
Import PipelineWriteRsPins.
From Huma Require Import HumaDutPipelineWriteRsMux.

From Huma Require Import HumaDutLdOwnerRead HumaDutPipelineWriteReplyPins HumaDutPipelineWriteDcl HumaDutReadRoute.
Module PipelineWriteReply.
Local Opaque NpcDeepLdWires.wires.
Import PipelineWriteRsMux.
Lemma back d st q i:observed d st -> 0<=q<64 -> (14<=i<18)%nat ->
 word st (id (PipelineWriteReplyPins.ok q i))=1 ->
 word st (id (ep q i))=word st (LdOwnerRead.ff q 3) ->
 exists l,(14<=l<=i)%nat /\ response st q l /\ word st (id (snd (PipelineWriteDcl.access l)))=0.
Proof.
 intros H Q. induction i as [|i IH];[lia|]. intros I V E.
 pose proof (proj2 (proj2 (PipelineWriteRsPins.verified _ Q))) as R. destruct (R _ I) as [T [G _]].
 pose proof (proj2 (PipelineWriteReplyPins.verified _ Q)) as D.
 pose proof (PipelineWriteReplyPins.pin _ I) as O.
 rewrite (sample _ _ _ H Q (S i) ep 4 (tap_expr 4 (stamp (S i))) _ I ltac:(lia)
   (good_tap _ _ H 4 _ ltac:(lia) (proj1 (proj2 (ports _ I))))
   ltac:(intros m M;exact (width_of _ _ _ (proj1 (R m M)))) T) in E.
 rewrite (sample _ _ _ H Q (S i) PipelineWriteReplyPins.ok 1 (op (PipelineWriteReplyPins.replay (S i))) _ I ltac:(lia)
   (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ O))
   ltac:(intros m M;exact (width_of _ _ _ (D m M))) (D _ I)) in V.
 destruct (flag st (id (gate q (S i)))) eqn:F.
 - exists (S i). split;[lia|]. split;[exact (recover _ _ _ H Q _ I F E)|].
   destruct (PipelineWriteDcl.verify _ I) as (_&_&A&_).
   exact (PipelineWriteDcl.replay _ _ _ _ H A O (proj2 (Z.eqb_eq _ _) V)).
 - destruct (Nat.eqb_spec (S i) 14);[discriminate V|].
   replace (S i-1)%nat with i in V,E by lia.
   destruct (IH ltac:(lia) V E) as (l&B&A). exists l. split;[lia|exact A].
Qed.
Lemma match_slot d st q:observed d st -> 0<=q<64 -> PipelineWriteDc.returned st q=true ->
 word st (id (NpcDeepLdWires.wires q 49%nat))=1 ->
 exists l,(14<=l<18)%nat /\ PipelineWriteRsMux.response st q l /\ word st (id (snd (PipelineWriteDcl.access l)))=0.
Proof.
 intros H Q E W0. unfold PipelineWriteDc.returned in E. rewrite (proj2 (PipelineWriteDc.linked_q _ Q)) in E.
 pose proof (NpcDeepLdWires.verified _ Q) as V. unfold NpcDeepLdWires.check in V.
 set (p:=NpcDeepLdWires.wires q) in *.
 destruct (andb_prop _ _ V) as [A _]. destruct (andb_prop _ _ A) as [_ B].
 destruct (andb_prop _ _ B) as [_ C]. destruct (andb_prop _ _ C) as [_ D].
 destruct (andb_prop _ _ D) as [F G]. destruct (andb_prop _ _ F) as [X Y].
 destruct (andb_prop _ _ G) as [Z U]. destruct (andb_prop _ _ U) as [R _].
 unfold wiretest in X,Z. apply drive_ok in X,Z.
 destruct (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ Z (width_of _ _ _ X) (width_ok _ _ _ R) E) as [L M].
 unfold flag in L. apply Z.eqb_eq in L.
 destruct (PipelineWriteRsPins.verified _ Q) as (J&T&W).
 destruct (PipelineWriteEpoch.verified _ Q) as (X0&X1&_).
 pose proof (ExLoadAgSelect.equal _ _ H
  (let l:=p 44%nat in Stq.Pin (id l) (ReadZero.page l) (idx l)) 4
  (op (PipelineWriteEpoch.addr q)) (op (ep q 17)) _ _ J
  (PhysicalPc.get _ _ H _ _ _ _ X1) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (proj1 (W 17%nat ltac:(lia)))))) as Match.
 cbn [Stq.id] in Match. rewrite (ReadRoute.bit_value _ _ _ _ Match),Z.eqb_eq,X0 in M.

 unfold p in W0. rewrite <- (proj1 (PipelineWriteReplyPins.verified _ Q)) in W0.
 destruct (back _ _ _ 17%nat H Q ltac:(lia) W0 (eq_sym M)) as (l&I&O).
 exists l. split;[lia|exact O].
Qed.
End PipelineWriteReply.
