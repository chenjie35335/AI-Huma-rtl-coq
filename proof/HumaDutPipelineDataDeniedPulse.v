From Huma Require Import HumaDutStore.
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

From Huma Require Import HumaDutTrace HumaDutEdge.

Import HumaNative.

From Huma Require Import HumaDutStqStaMode HumaDutWalkNext.

From Huma Require Import HumaDutNpcDeepStaTlbRecord HumaDutNpcDeepStaTlbChannel
 HumaDutPtwNextDrobCheck HumaDutPtwNextDrobStep HumaDutPtwNextDrobHistory HumaDutPtwNextDrobRead
 HumaDutPtwNextDrob HumaDutPtwNextDport HumaDutPipelineSv32Store HumaDutStqStaMode HumaDutCapture
 HumaDutMatchFtqLogic.

From Huma Require Import HumaDutNpcDeepStaTlbLast HumaDutNpcDeepStaTlbRoute HumaDutNpcDeepStaTlbPins
 HumaDutMatchDecodeBus HumaDutCsrIrq HumaDutGuard HumaDutReadRoute.
From Huma Require Import HumaDutPipelineDrobCanon HumaDutNpcDeepStaTlbMux HumaDutExLoadResponse HumaDutLoadAddress HumaDutReclaim
 HumaDutPtwNextDPaths HumaDutStqWrite HumaDutStqStaBare HumaDutStqStaResult HumaDutArbKill HumaDutNpcDeepLoadTlbChannel.
From Huma Require Import HumaDutPipelineDrobPulse HumaDutPipelineDataBypassSignals HumaDutPipelineDataBypassConsumed.
Module PipelineDataDeniedPulse.
Import PipelineDrobPulse NativeStore PtwDPaths.
Definition fault st i:=flag st (id (pf (row i)))=true.
Lemma fire_eq d st i (H:observed d st) (I:(i<7)%nat) :
 flag st (id(fire(row i)))=true <-> flag st (id(hit(row i)))=true \/ fault st i.
Proof.
 assert (W:wiring (row i)) by (apply (proj1 (Forall_forall _ _) wires);apply nth_In;exact I). destruct W as (O&X&D&_).
 unfold fault. rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor _ _ H _ _ _ _ _ _ _ O
 (tap_bit _ _ H _ _ _ X) (tap_bit _ _ H _ _ _ (width_of _ _ _ D)))). apply orb_true_iff.
Qed.
Lemma sent d st i (H:observed d st) (I:(i<7)%nat):
 PipelineDataBypassSignals.sent st i -> ~PipelineDataBypassConsumed.valid st i -> fault st i.
Proof.
 assert (E:PipelineDataBypassSignals.sent st i -> flag st (id(fire(row i)))=true).
 { do 7 (destruct i;[auto|]);lia. }
 assert (V:flag st (id(hit(row i)))=true -> PipelineDataBypassConsumed.valid st i).
 { do 7 (destruct i;[auto|]);lia. }
 intros F W. destruct (proj1 (fire_eq _ _ _ H I) (E F)) as [A|A];[contradiction (W (V A))|exact A].
Qed.
Lemma pulse d st i:observed d st -> routed d st -> (i<7)%nat ->
 StqStaMode.direct st=false -> let v:=row i in fault st i ->
 (flag st (id (a v))=true /\ flag st (id (off v))=false /\ flag st (id(nc v))=false /\ sense st (id(code v),1)=true).
Proof.
 intros H U I Mode v F.
 assert (W:wiring v) by (apply (proj1 (Forall_forall _ _) wires);apply nth_In;exact I).
 destruct W as (O&X&D&G&J&S&B&A&E&T&Y&L&M&R&P&N&Q).
 unfold fault in F. fold v in F. rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ D (tap_bit _ _ H _ _ _ G) (tap_bit _ _ H _ _ _ J))) in F.
 destruct (andb_prop _ _ F) as [C K].
 assert (Z1:flag st (id(ok v))=true /\ flag st (id(eqn v))=true).
 { destruct (Z.eqb_spec (id (h v)) (id (eqn v))) as [Id|Ne].
   - destruct S as [V S]. rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ S (tap_bit _ _ H _ _ _ V) (tap_bit _ _ H _ _ _ (width_of _ _ _ B)))) in C.
     rewrite Id in K. exact (conj (proj2 (andb_prop _ _ C)) K).
   - rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ S (tap_bit _ _ H _ _ _ (width_of _ _ _ B)) (tap_bit _ _ H _ _ _ (width_of _ _ _ T)))) in K.
     exact (andb_prop _ _ K). }
 destruct Z1 as [Active Paid]. rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ B (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ E))) in Active.
 pose proof (proj1 (andb_prop _ _ Active)) as Act.
 assert (Zero:flag st (id(off v))=false).
 { rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ L (tap_bit _ _ H _ _ _ A) (StqWrite.flagbit _ _ H StqStaBare.bare (proj1 StqStaBare.checked)))).
   rewrite Act,(StqStaResult.bare_eq _ _ H),(StqStaMode.effective_dut _ _ H),Mode. reflexivity. }
 pose proof (canonical _ _ _ H I) as Canon. change (flag st (id(nc v))=false) in Canon.
 split;[exact Act|split;[exact Zero|split;[exact Canon|]]].
 pose proof (high _ _ v H (width_of _ _ _ M) Y T Paid) as One.
 unfold flag in One.
 rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) M (tap_bit _ _ H _ _ _ (width_of _ _ _ L))
   ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ (proj1 R)))),Zero,
   (NpcDeepStaTlbMux.pass _ _ H U 1 _ _ _ _ ltac:(lia) R (width_of _ _ _ L) (width_of _ _ _ P) Zero),
   (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 1 _ ltac:(lia) P (tap_bit _ _ H _ _ _ N)
     ltac:(split;[lia|reflexivity]) (good_tap _ _ H 1 _ ltac:(lia) Q)),Canon in One.
 change ((bitSlice (word st (id(code v))) 1 (1+1)=?1)=true) in One. rewrite Reclaim.extract in One by lia. exact One.
Qed.
End PipelineDataDeniedPulse.

