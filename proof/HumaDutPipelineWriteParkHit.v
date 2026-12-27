From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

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
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

Import LoadLogic.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutNpcDeepLdGate HumaDutStq HumaDutNpcBankCheck.
From Huma Require Import HumaDutNpcDeepLdEval.
From Huma Require Import HumaDutNpcDeepLdWires.
From Huma Require Import HumaDutPipelineWriteDc HumaDutNpcDeepLdKeep.

From Huma Require Import HumaDutReadRoute HumaDutNpcDeepLdFlush HumaDutPipelineWriteReply.
Import ReadZero NpcBankCheck NpcDeepLdEval NpcDeepLdWires NpcDeepLdKeep PipelineWriteDc.
From Huma Require Import HumaDutPipelineWriteParkPins.
Import NpcDeepLdGate PipelineWriteParkPins.
Local Opaque NpcDeepLdGate.route NpcDeepLdWires.wires PipelineWriteParkPins.pin.

From Huma Require Import HumaDutPipelineWriteParkData HumaDutPipelineWriteParkState
 HumaDutPipelineWriteRows HumaDutPipelineWriteMixed HumaDutPipelineWriteFault
 HumaDutPipelineWriteDcl HumaDutNpcDeepLdState HumaDutEdge HumaDutTrace.

Module PipelineWriteParkHit.
Lemma miss d st q:observed d st -> 0<=q<64 -> PipelineWriteDc.returned st q=true ->
 word st (id (wires q 49%nat))<>1 -> flag st (id (wires q 27%nat))=true.
Proof.
 intros H Q R O. unfold PipelineWriteDc.returned in R. rewrite (proj2 (PipelineWriteDc.linked_q _ Q)) in R.
 pose proof (PipelineWriteParkPins.verified _ Q) as G. unfold PipelineWriteParkPins.ok in G.
 destruct (andb_prop _ _ G) as [G21 _].
 destruct (andb_prop _ _ G21) as [G20 _].
 destruct (andb_prop _ _ G20) as [G19 _].
 destruct (andb_prop _ _ G19) as [G18 _].
 destruct (andb_prop _ _ G18) as [G17 _].
 destruct (andb_prop _ _ G17) as [G16 _].
 destruct (andb_prop _ _ G16) as [G15 _].
 destruct (andb_prop _ _ G15) as [G14 _].
 destruct (andb_prop _ _ G14) as [G13 _].
 destruct (andb_prop _ _ G13) as [G12 _].
 destruct (andb_prop _ _ G12) as [G11 _].
 destruct (andb_prop _ _ G11) as [G10 _].
 destruct (andb_prop _ _ G10) as [G9 _].
 destruct (andb_prop _ _ G9) as [G8 _].
 destruct (andb_prop _ _ G8) as [G7 _].
 destruct (andb_prop _ _ G7) as [G6 _].
 destruct (andb_prop _ _ G6) as [G5 _].
 destruct (andb_prop _ _ G5) as [G4 _].
 destruct (andb_prop _ _ G4) as [G3 _].
 destruct (andb_prop _ _ G3) as [G2 _].
 destruct (andb_prop _ _ G2) as [_ A]. apply drive_ok in A.
 pose proof (NpcDeepLdWires.verified _ Q) as V. unfold NpcDeepLdWires.check in V. set (w:=wires q) in *.
 destruct (andb_prop _ _ V) as [Va Vb]. clear V.
 destruct (andb_prop _ _ Va) as [_ Vab]. clear Va.
 destruct (andb_prop _ _ Vab) as [_ Vabb]. clear Vab.
 destruct (andb_prop _ _ Vabb) as [_ Vabbb]. clear Vabb.
 destruct (andb_prop _ _ Vabbb) as [_ Vabbbb]. clear Vabbb.
 destruct (andb_prop _ _ Vabbbb) as [C34 Vabbbbb]. clear Vabbbb.
 destruct (andb_prop _ _ Vabbbbb) as [_ C36]. clear Vabbbbb.
 destruct (andb_prop _ _ Vb) as [Vba _]. clear Vb.
 destruct (andb_prop _ _ Vba) as [Vbaa _]. clear Vba.
 destruct (andb_prop _ _ Vbaa) as [Vbaaa _]. clear Vbaa.
 destruct (andb_prop _ _ Vbaaa) as [_ Vbaaab]. clear Vbaaa.
 destruct (andb_prop _ _ Vbaaab) as [C39 _]. clear Vbaaab.
 unfold wiretest in C34,C36. apply drive_ok in C34,C36. fold w in A.
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ C34)) as B. rewrite R in B.
 pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ C39)) as X.
 unfold flag in X. rewrite (proj2 (Z.eqb_neq _ _) O) in X.
 pose proof (Stq.neg _ _ H (let k:=w 45%nat in Stq.Pin (id k) (ReadZero.page k) (idx k)) _ false A X) as Y.
 exact (ReadRoute.bit_value _ _ _ _ (Stq.conjunction _ _ H
   (let k:=w 27%nat in Stq.Pin (id k) (ReadZero.page k) (idx k)) _ _ true true C36 B Y)).
Qed.
Theorem current init env s j q:DutTrace.legal init env s (S j) -> 0<=q<64 ->
 state (fst(s(S j))) q=9 -> flag (fst(s j)) (PipelineWriteRows.bank true q)=true ->
 exists l,(14<=l<18)%nat /\ PipelineWriteDcl.returned (fst(s j)) q l /\
 PipelineWriteFault.current (fst(s j)) q l=true.
Proof.
 intros L Q V B.
 destruct (Stq.on_trace _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (d&H&U).
 assert (E:PipelineWriteDc.returned (fst(s j)) q=true).
 { rewrite (proj2 (PipelineWriteMixed.aligned _ Q)) in B. exact B. }
 assert (X:word (fst(s j)) (id (wires q 49%nat))=1).
 { destruct (Z.eq_dec (word (fst(s j)) (id (wires q 49%nat))) 1) as [X|X];[exact X|].
   pose proof (miss _ _ _ H Q E X) as Y.
   pose proof (PipelineWriteParkData.blocked _ _ _ H U Q Y (PipelineWriteParkState.blocked _ _ _ H Q Y)) as W.
   assert (R:NpcDeepLdState.busy (fst(s(S j))) q=true) by (unfold NpcDeepLdState.busy;unfold state in V;rewrite V;reflexivity).
   pose proof (proj2 (NpcDeepLdState.step _ _ _ _ _ L Q R)) as Z.
   change (state (fst(s(S j))) q=word (fst(s j)) (id (incoming q))) in Z.
   rewrite (NpcDeepLdFlush.forward _ _ H _ Q),V in Z. contradiction (W (eq_sym Z)). }
 destruct (PipelineWriteReply.match_slot _ _ _ H Q E X) as (l&I&(F&T&A&Y)&P).
 exists l. split;[exact I|]. split;[exact (conj F (conj T (conj P (conj A B))))|].
 exact (proj2 (Z.eqb_eq _ _) Y).
Qed.
End PipelineWriteParkHit.
