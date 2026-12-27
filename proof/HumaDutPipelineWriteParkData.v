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

Module PipelineWriteParkData.
Lemma blocked d st q:observed d st -> routed d st -> 0<=q<64 ->
 flag st (id (wires q 27%nat))=true ->
 word st (id (earlier (route q)))<>9 -> NpcDeepLdFlush.value_in st q<>9.
Proof.
 intros H U Q V Y.
 destruct (PipelineWriteParkCtrl.decode _ _ H q Q V) as [F B].
 destruct (NpcDeepLdGate.valid _ Q) as (_&_&_&_&_&_&_&_&E&A&_&_&_&_&W&K&_&_&R&J).
 unfold NpcDeepLdFlush.value_in,NpcDeepLdFlush.waking.
 destruct (NpcDeepLdFlush.replay _ _);[discriminate|]. destruct (flag st (id (wake (route q)))) eqn:G.
 2:{ destruct (NpcDeepLdFlush.killed st q),(LdOwnerUpdate.allocated st q);congruence. }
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

 pose proof (option_ _ _ H _ _ _ _ J A E ltac:(lia) ltac:(lia) Y) as X.
 pose proof (option_ _ _ H _ _ _ _ R (width_of _ _ _ K) (width_of _ _ _ J) ltac:(lia) ltac:(lia) X) as Z.
 rewrite (forced _ _ H _ _ _ _ U P21 (width_of _ _ _ W) (width_of _ _ _ P18) P22 G).
 rewrite (pmux _ _ H _ _ _ _ _ _ _ U P18
    (width_of _ _ _ (drive_ok _ _ _ _ P7)) (width_of _ _ _ (drive_ok _ _ _ _ P11)) P19
    (width_of _ _ _ P16) (width_ok _ _ _ P20) (width_of _ _ _ R) F B).
 rewrite (forced _ _ H _ _ _ _ U P16 (width_of _ _ _ W) (width_of _ _ _ P14) P17 G).
 rewrite (forced _ _ H _ _ _ _ U P14 (width_of _ _ _ (drive_ok _ _ _ _ P7)) (width_of _ _ _ P12) P15 F).
 exact (option_ _ _ H _ _ _ _ P12 (width_ok _ _ _ P13) (width_of _ _ _ R) ltac:(lia) ltac:(lia) Z).
Qed.
End PipelineWriteParkData.
