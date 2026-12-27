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

From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcBankCheck.

From Huma Require Import HumaDutNpcDeepLdWires.

From Huma Require Import HumaDutNpcDeepLdFlush.
Import ReadZero NpcBankCheck NpcDeepLdWires.
From Huma Require Import HumaDutPipelineWriteParkPins.
Import NpcDeepLdGate PipelineWriteParkPins.
Local Opaque NpcDeepLdGate.route NpcDeepLdWires.wires PipelineWriteParkPins.pin.
From Huma Require Import HumaDutLdOwnerUpdate HumaDutPipelineWriteParkCtrl HumaDutPipelineWriteParkLogic.
Import PipelineWriteParkLogic.

From Huma Require Import HumaDutExLoadResponse HumaDutPc.
From Huma Require Import HumaDutPipelineLoadWakeIdle HumaDutPipelineLoadWakePins HumaDutPipelineLoadWakeCtrl
 HumaDutNpcDeepLdKeep HumaDutNpcDeepLdEval HumaDutReclaim.
Local Opaque PipelineLoadWakePins.pin PipelineLoadWakePins.ew.
From Huma Require Import HumaDutStore.
Module PipelineLoadWakeGo.
Definition target x:=x=6 \/ x=9 \/ x=10.
Section Gates.
Variables d st:State.
Hypothesis H:observed d st.
Lemma sampled l j:atwidth l 43 -> 0<=j<43 ->
 ev d st (tap_expr 1 (t l 43 j))=NativeStore.value 1 (Z.b2z (Z.testbit (word st (id l)) j)).
Proof.
 intros W Q. rewrite <-Reclaim.extract by lia.
 destruct (good_tap _ _ H 1 (t l 43 j) ltac:(lia) ltac:(split;[exact W|cbn [t offset size];lia])) as [B T].
 change (0<=bitSlice (word st (id l)) j (j+1)<2) in B.
 rewrite T. f_equal. change (bitSlice (word st (id l)) j (j+1)=Z.b2z (bitSlice (word st (id l)) j (j+1)=?1)).
 destruct (Z.eqb_spec (bitSlice (word st (id l)) j (j+1)) 1);cbn;lia.
Qed.
Lemma retry q:routed d st -> 0<=q<64 ->
 let g:=route q in let p:=pin q in
 flag st (id (wake g))=true -> flag st (id (p 9%nat))=true ->
 ~target (word st (id (alive g))) -> target (word st (id (p 18%nat))) ->
 Z.testbit (word st (PipelineLoadWakePins.ew q)) 41=true.
Proof.
 intros U Q g p V F Z Y.
 destruct (NpcDeepLdGate.valid _ Q) as (_&_&_&_&_&_&_&_&E&A&_&_&_&_&W&K&_&_&R&J).
 pose proof (PipelineWriteParkPins.verified q Q) as T. unfold PipelineWriteParkPins.ok in T.
 fold p in T.
 destruct (andb_prop _ _ T) as [D21 _].
 destruct (andb_prop _ _ D21) as [D20 _].
 destruct (andb_prop _ _ D20) as [D19 _].
 destruct (andb_prop _ _ D19) as [D18 _].
 destruct (andb_prop _ _ D18) as [D17 _].
 destruct (andb_prop _ _ D17) as [D16 _].
 destruct (andb_prop _ _ D16) as [D15 _].
 destruct (andb_prop _ _ D15) as [D14 _].
 destruct (andb_prop _ _ D14) as [D13 _].
 destruct (andb_prop _ _ D13) as [D12 _].
 destruct (andb_prop _ _ D12) as [D11 _].
 destruct (andb_prop _ _ D11) as [_ P11]. apply drive_ok in P11.
 pose proof (PipelineLoadWakePins.verified q Q) as D. unfold PipelineLoadWakePins.ok in D.
 set (a:=PipelineLoadWakePins.pin q) in *. fold g p in D.
 destruct (andb_prop _ _ D) as [L11 C12].
 destruct (andb_prop _ _ L11) as [L10 C11].
 destruct (andb_prop _ _ L10) as [L9 C10].
 destruct (andb_prop _ _ L9) as [L8 C9].
 destruct (andb_prop _ _ L8) as [L7 C8].
 destruct (andb_prop _ _ L7) as [L6 C7].
 destruct (andb_prop _ _ L6) as [L5 C6].
 destruct (andb_prop _ _ L5) as [L4 C5].
 destruct (andb_prop _ _ L4) as [L3 C4].
 destruct (andb_prop _ _ L3) as [L2 C3].
 destruct (andb_prop _ _ L2) as [C1 C2].
 apply drive_ok in C1,C3,C5,C6,C8,C10. apply Z.eqb_eq in C12.
 rewrite (forced _ _ H _ _ _ _ U C1 (width_of _ _ _ W) (width_of _ _ _ C3) C2 V),
 (forced _ _ H _ _ _ _ U C3 (width_of _ _ _ P11) (width_of _ _ _ C5) C4 F),
 (ExLoadResponse.conditional _ _ H _ 4 _ _ _ _ 6 _ ltac:(lia) C5 (sampled _ 41 (width_ok _ _ _ C11) ltac:(lia)) ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ C6))),C12 in Y.
 destruct (Z.testbit _ 41) eqn:X;[reflexivity|].
 rewrite (forced _ _ H _ _ _ _ U C6 (width_of _ _ _ W) (width_of _ _ _ C8) C7 V),
 (forced _ _ H _ _ _ _ U C8 (width_of _ _ _ P11) (width_of _ _ _ C10) C9 F),
 (ExLoadResponse.conditional _ _ H _ 4 _ _ _ _ 5 _ ltac:(lia) C10 (sampled _ 42 (width_ok _ _ _ C11) ltac:(lia)) ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ R))) in Y.
 destruct (Z.testbit _ 42);[destruct Y as [Y|[Y|Y]];discriminate|contradiction].
Qed.
End Gates.

Lemma written d st q:observed d st -> routed d st -> 0<=q<64 ->
 NpcDeepLdKeep.writing st q=false -> NpcDeepLdFlush.waking st q=true ->
 target (NpcDeepLdFlush.value_in st q) -> Z.testbit (word st (PipelineLoadWakePins.ew q)) 41=true.
Proof.
 intros H U Q A0 V Y.
 pose proof (PipelineLoadWakeIdle.early d st q H Q A0 V) as X.
 destruct (NpcDeepLdGate.valid _ Q) as (_&_&_&_&_&_&_&_&E&A&_&_&_&_&W&K&_&_&R&J).
 unfold NpcDeepLdFlush.value_in in Y. rewrite V in Y.
 destruct (NpcDeepLdFlush.replay st q);[destruct Y as [Y|[Y|Y]];discriminate|].
 unfold NpcDeepLdFlush.waking in V.
 pose proof (PipelineWriteParkPins.verified q Q) as D. unfold PipelineWriteParkPins.ok in D.
 set (p:=pin q) in *. set (w:=wires q) in *. set (g:=route q) in *.
 destruct (andb_prop _ _ D) as [D21 P22].
 destruct (andb_prop _ _ D21) as [D20 P21].
 destruct (andb_prop _ _ D20) as [D19 P20].
 destruct (andb_prop _ _ D19) as [D18 P19].
 destruct (andb_prop _ _ D18) as [D17 P18].
 destruct (andb_prop _ _ D17) as [D16 P17].
 destruct (andb_prop _ _ D16) as [D15 P16].
 destruct (andb_prop _ _ D15) as [D14 P15].
 destruct (andb_prop _ _ D14) as [D13 P14].
 destruct (andb_prop _ _ D13) as [D12 P13].
 destruct (andb_prop _ _ D12) as [D11 P12].
 destruct (andb_prop _ _ D11) as [D10 P11].
 destruct (andb_prop _ _ D10) as [D9 _].
 destruct (andb_prop _ _ D9) as [D8 _].
 destruct (andb_prop _ _ D8) as [D7 _].
 destruct (andb_prop _ _ D7) as [D6 P7].
 destruct (andb_prop _ _ D6) as [D5 _].
 destruct (andb_prop _ _ D5) as [D4 _].
 destruct (andb_prop _ _ D4) as [D3 _].
 destruct (andb_prop _ _ D3) as [D2 _].
 destruct (andb_prop _ _ D2) as [D1 _].
 destruct (andb_prop _ _ D1) as [P0 _].
 apply drive_ok in P12.
 apply drive_ok in P14.
 apply drive_ok in P16.
 apply drive_ok in P18.
 apply drive_ok in P21.


 assert (Z:~target (word st (id (alive g)))).
 { rewrite (ExLoadResponse.conditional _ _ H _ 4 _ _ _ _ 0 _ ltac:(lia) R
     (tap_bit _ _ H _ _ _ (width_of _ _ _ K)) ltac:(split;[lia|reflexivity])
     (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ J))),
     (ExLoadResponse.conditional _ _ H _ 4 _ _ _ _ 1 _ ltac:(lia) J
     (tap_bit _ _ H _ _ _ A) ltac:(split;[lia|reflexivity])
     (PhysicalPc.get _ _ H _ _ _ _ E)).
   destruct (flag st (id (kill g))), (flag st (id (alloc g)));unfold target in *;lia. }
 rewrite (forced _ _ H _ _ _ _ U P21 (width_of _ _ _ W) (width_of _ _ _ P18) P22 V) in Y.
 rewrite (PipelineLoadWakeCtrl.pmux _ _ H _ _ _ _ _ _ _ U P18
    (width_of _ _ _ (drive_ok _ _ _ _ P7)) (width_of _ _ _ (drive_ok _ _ _ _ P11)) P19
    (width_of _ _ _ P16) (width_ok _ _ _ P20) (width_of _ _ _ R) (PipelineLoadWakeCtrl.decode _ _ H q Q)) in Y.
 destruct (flag st (id (p 5%nat))) eqn:F.
 - rewrite (forced _ _ H _ _ _ _ U P16 (width_of _ _ _ W) (width_of _ _ _ P14) P17 V),
   (forced _ _ H _ _ _ _ U P14 (width_of _ _ _ (drive_ok _ _ _ _ P7)) (width_of _ _ _ P12) P15 F),
   (ExLoadResponse.conditional _ _ H _ 4 _ _ _ _ 5 _ ltac:(lia) P12
    (tap_bit _ _ H _ _ _ (width_ok _ _ _ P13)) ltac:(split;[lia|reflexivity])
    (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ R))) in Y.
   destruct (flag st (id (p 11%nat)));[destruct Y as [Y|[Y|Y]];discriminate|contradiction].
 - destruct (flag st (id (p 9%nat))) eqn:B;[exact (retry d st H q U Q V B Z Y)|contradiction].
Qed.
End PipelineLoadWakeGo.
