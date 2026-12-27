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
Module PipelineWriteRs.
Local Opaque NpcDeepLdWires.wires.
Lemma match_slot d st q:observed d st -> 0<=q<64 -> PipelineWriteDc.returned st q=true ->
 exists l,(14<=l<18)%nat /\ PipelineWriteRsMux.response st q l.
Proof.
 intros H Q E. unfold PipelineWriteDc.returned in E. rewrite (proj2 (PipelineWriteDc.linked_q _ Q)) in E.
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
 assert (S:word st (id (hit q 17))=1).
 { rewrite T. destruct (andb_prop _ _ V) as [A0 _].
   destruct (andb_prop _ _ A0) as [_ A1]. destruct (andb_prop _ _ A1) as [_ A2].
   destruct (andb_prop _ _ A2) as [A3 _]. destruct (andb_prop _ _ A3) as [_ A4].
   destruct (andb_prop _ _ A4) as [A5 A6]. unfold NpcDeepLdEval.test in A6. apply drive_ok in A6.
   destruct (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ X (width_ok _ _ _ Y) (width_of _ _ _ A6)
     (proj2 (Z.eqb_eq _ _) L)) as [P _]. exact (proj1 (Z.eqb_eq _ _) P). }
 destruct (PipelineWriteRsMux.back _ _ _ H Q 17%nat ltac:(lia) S (eq_sym M)) as (l&I&O).
 exists l. split;[lia|exact O].
Qed.
End PipelineWriteRs.
