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
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck HumaDutResult HumaDutReclaim HumaDutReadRoute
 HumaDutTrace.

From Huma Require Import HumaDutStqWrite HumaDutPtwNextDWrite.

From Huma Require Import HumaDutNpcDeepStaTlbWrite HumaDutStq.

From Huma Require Import HumaDutNpcDeepStaTlbRows HumaDutNpcDeepStaTlbMemory HumaDutNpcDeepStaTlbSource HumaDutNpcDeepStaTlbResident HumaDutNpcDeepLoadTlbResident HumaDutSelect HumaDutStore HumaNative.
From Huma Require Import HumaDutPack HumaDutGuard HumaDutPipelineDataCompare HumaDutPipelineDataForm HumaDutWalkNextBarePhase HumaDutPtwNext HumaDutPc.
From Huma Require Import HumaDutPipelineDataMatch.
Module PipelineDataVerified.
Import NpcBankCheck HumaNative PipelineDataCompare PipelineDataMatch.
Local Opaque PipelineDataCompare.request PipelineDataCompare.bundle PipelineDataCompare.field_r.
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Lemma drop l a b:drives l 1 (gate a b) -> atwidth a 1 -> atwidth b 1 ->
 flag st (id l)=true -> flag st (id a)=false /\ flag st (id b)=true.
Proof.
 intros T A B. pose proof (ReadRoute.bit_value _ _ _ _ (gate_drop _ _ H _ _ _ _ _ _ _ T
  (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ B))) as E.
 rewrite E,andb_true_iff,negb_true_iff. auto.
Qed.
Lemma equal i q l off:(i<7)%nat -> 0<=off<=10 ->
 located (Bus.page (field_l q 0)) (Bus.index (field_l q 0)) (key (field_l q 0)) 20 ->
 drives l 1 (cmp i q off) -> flag st (id l)=false ->
 StqWrite.cut (PipelineDataForm.vpn st q) off 10=StqWrite.cut (va st i) off 10.
Proof.
 intros I O L D A.
 destruct (rhs st i off I O) as [B Y]. rewrite <- Y.
 assert (T:proper 10 (field_l q off)) by (split;[exact L|change (0<=off /\ off+10<=20 /\ 20<2^32);lia]).
 pose proof (ne _ _ H _ _ _ _ _ _ _ D (good_tap _ _ H 10 _ ltac:(lia) T) (good_tap _ _ H 10 _ ltac:(lia) B) A) as E.
 unfold PipelineDataForm.vpn. replace (NpcDeepStaTlbRows.tag q + -1) with (NpcDeepStaTlbRows.tag q-1) by lia. exact E.
Qed.
Lemma valid i q:(i<7)%nat -> 0<=q<64 -> flag st (id (request i q))=true ->
 StqWrite.cut (PipelineDataForm.vpn st q) 10 10=StqWrite.cut (va st i) 10 10 /\
 (PipelineDataForm.depth st q=0 -> StqWrite.cut (PipelineDataForm.vpn st q) 0 10=StqWrite.cut (va st i) 0 10).
Proof.
 intros I Q V.
 pose proof (proj1 (forallb_forall _ _) PipelineDataCompare.all i (proj2 (in_seq 7 0 i) ltac:(lia))) as X.
 pose proof (proj1 (forallb_forall _ _) X (Z.to_nat q) (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as A.
 cbv beta in A. rewrite Z2Nat.id in A by lia. unfold verify in A. cbv zeta in A.
 rewrite !andb_true_iff in A. destruct A as [[[[[[[[[R A] C] D] E] F] G] B] T] L].
 apply drive_ok in R,A,C,D,E,G. apply signed_ok in F. apply width_ok in B,T. apply ResultCheck.atw_ok in L.
 assert (P:proper 1 (t (ReadZero.L 236228 849 256) 64 q)).
 { split;[vm_compute;auto|]. change (0<=q /\ q+1<=64 /\ 64<2^32);lia. }
 destruct (good_tap _ _ H 1 _ ltac:(lia) P) as [X0 Y]. destruct (bool1 _ X0) as [b W]. rewrite W in Y.
 pose proof (ReadRoute.bit_value _ _ _ _ (ReadZero.logical _ _ H _ _ _ b _ R Y (tap_bit _ _ H _ _ _ (width_of _ _ _ A)))) as K.
 rewrite K in V. apply andb_prop in V as [_ V].
 destruct (drop _ _ _ A (width_of _ _ _ C) (width_of _ _ _ D) V) as [P1 P2].
 split;[exact (equal _ _ _ 10 I ltac:(lia) L C P1)|].
 intro Z. destruct (drop _ _ _ D (width_of _ _ _ E) B P2) as [P3 _].
 pose proof (ReadRoute.bit_value _ _ _ _ (ReadZero.logical _ _ H _ _ _ _ _ E
 (tap_bit _ _ H _ _ _ (width_of _ _ _ F)) (tap_bit _ _ H _ _ _ (width_of _ _ _ G)))) as M.
 rewrite M,(level_zero _ _ H q _ F T Z) in P3.
 exact (equal _ _ _ 0 I ltac:(lia) L G P3).
Qed.
End Run.
End PipelineDataVerified.
