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
From Huma Require Import HumaDutNpcDeepLdEval.
From Huma Require Import HumaDutNpcDeepLdWires.

From Huma Require Import HumaDutExLoadResponse.
Import ReadZero NpcBankCheck NpcDeepLdEval NpcDeepLdWires.
From Huma Require Import HumaDutPipelineWriteParkPins HumaDutPc.
Import NpcDeepLdGate PipelineWriteParkPins.
Local Opaque NpcDeepLdGate.route NpcDeepLdWires.wires PipelineWriteParkPins.pin.
From Huma Require Import HumaDutPipelineWriteParkLogic.
Import PipelineWriteParkLogic.

Module PipelineWriteParkState.
Lemma blocked d st q:observed d st -> 0<=q<64 ->
 flag st (id (wires q 27%nat))=true ->
 word st (id (earlier (route q)))<>9.
Proof.
 intros H Q B.
 pose proof (PipelineWriteParkPins.verified q Q) as D. unfold PipelineWriteParkPins.ok in D.
 set (p:=pin q) in *. set (w:=wires q) in *. set (g:=route q) in *.
 destruct (andb_prop _ _ D) as [D21 _].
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
 destruct (andb_prop _ _ D11) as [D10 _].
 destruct (andb_prop _ _ D10) as [D9 _].
 destruct (andb_prop _ _ D9) as [D8 _].
 destruct (andb_prop _ _ D8) as [D7 _].
 destruct (andb_prop _ _ D7) as [D6 _].
 destruct (andb_prop _ _ D6) as [D5 _].
 destruct (andb_prop _ _ D5) as [D4 _].
 destruct (andb_prop _ _ D4) as [D3 _].
 destruct (andb_prop _ _ D3) as [D2 _].
 destruct (andb_prop _ _ D2) as [D1 _].
 destruct (andb_prop _ _ D1) as [P0 P1].
 apply drive_ok in P1.

 pose proof (NpcDeepLdWires.verified _ Q) as V. unfold NpcDeepLdWires.check in V. fold w. fold w in V.
 destruct (andb_prop _ _ V) as [Va Vb]. clear V.
 destruct (andb_prop _ _ Va) as [Vaa Vab]. clear Va.
 destruct (andb_prop _ _ Vaa) as [Vaaa Vaab]. clear Vaa.
 destruct (andb_prop _ _ Vaaa) as [Vaaaa _]. clear Vaaa.
 destruct (andb_prop _ _ Vaaaa) as [Vaaaaa Vaaaab]. clear Vaaaa.
 destruct (andb_prop _ _ Vaaaaa) as [_ C2]. clear Vaaaaa.
 destruct (andb_prop _ _ Vaaaab) as [C3 C4]. clear Vaaaab.
 destruct (andb_prop _ _ Vaab) as [Vaaba _]. clear Vaab.
 destruct (andb_prop _ _ Vaaba) as [Vaabaa _]. clear Vaaba.
 destruct (andb_prop _ _ Vaabaa) as [C10 _]. clear Vaabaa.
 destruct (andb_prop _ _ Vab) as [_ Vabb]. clear Vab.
 destruct (andb_prop _ _ Vabb) as [_ Vabbb]. clear Vabb.
 destruct (andb_prop _ _ Vabbb) as [_ Vabbbb]. clear Vabbb.
 destruct (andb_prop _ _ Vabbbb) as [_ Vabbbbb]. clear Vabbbb.
 destruct (andb_prop _ _ Vabbbbb) as [_ C36]. clear Vabbbbb.
 destruct (andb_prop _ _ Vb) as [Vba Vbb]. clear Vb.
 destruct (andb_prop _ _ Vba) as [Vbaa Vbab]. clear Vba.
 destruct (andb_prop _ _ Vbaa) as [_ Vbaab]. clear Vbaa.
 destruct (andb_prop _ _ Vbaab) as [_ Vbaabb]. clear Vbaab.
 destruct (andb_prop _ _ Vbaabb) as [_ Vbaabbb]. clear Vbaabb.
 destruct (andb_prop _ _ Vbaabbb) as [_ C45]. clear Vbaabbb.
 destruct (andb_prop _ _ Vbab) as [Vbaba _]. clear Vbab.
 destruct (andb_prop _ _ Vbaba) as [Vbabaa Vbabab]. clear Vbaba.
 destruct (andb_prop _ _ Vbabaa) as [C46 _]. clear Vbabaa.
 destruct (andb_prop _ _ Vbabab) as [C48 _]. clear Vbabab.
 destruct (andb_prop _ _ Vbb) as [Vbba Vbbb]. clear Vbb.
 destruct (andb_prop _ _ Vbba) as [Vbbaa Vbbab]. clear Vbba.
 destruct (andb_prop _ _ Vbbaa) as [_ Vbbaab]. clear Vbbaa.
 destruct (andb_prop _ _ Vbbaab) as [C57 _]. clear Vbbaab.
 destruct (andb_prop _ _ Vbbab) as [Vbbaba _]. clear Vbbab.
 destruct (andb_prop _ _ Vbbaba) as [C59 _]. clear Vbbaba.
 destruct (andb_prop _ _ Vbbb) as [Vbbba Vbbbb]. clear Vbbb.
 destruct (andb_prop _ _ Vbbba) as [Vbbbaa Vbbbab]. clear Vbbba.
 destruct (andb_prop _ _ Vbbbaa) as [C64 _]. clear Vbbbaa.
 destruct (andb_prop _ _ Vbbbab) as [C66 _]. clear Vbbbab.
 destruct (andb_prop _ _ Vbbbb) as [Vbbbba Vbbbbb]. clear Vbbbb.
 destruct (andb_prop _ _ Vbbbba) as [C68 _]. clear Vbbbba.
 destruct (andb_prop _ _ Vbbbbb) as [C70 Vbbbbbb]. clear Vbbbbb.
 destruct (andb_prop _ _ Vbbbbbb) as [C71 C72]. clear Vbbbbbb.
 apply Z.eqb_eq in C10. fold g in C10.
 unfold mux4 in C45,C46,C48,C59,C66,C70,C71,C72. unfold wiretest in C36,C57,C64,C68.
 apply drive_ok in C36.
 apply drive_ok in C45.
 apply drive_ok in C46.
 apply drive_ok in C48.
 apply drive_ok in C57.
 apply drive_ok in C59.
 apply drive_ok in C64.
 apply drive_ok in C66.
 apply drive_ok in C68.
 apply drive_ok in C70.
 apply drive_ok in C71.
 apply drive_ok in C72.
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ C36)) as U. rewrite B in U.
 assert (D0:word st (id (w 26%nat))=4).
 { exact (ExLoadResponse.conditional _ _ H _ 4 _ _ _ true 4 _ ltac:(lia) C46 U
   ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ C45))). }
 assert (Y:word st (id (w 24%nat))<>9).
 { exact (choices _ _ H _ _ _ _ 5 10 P1 (width_ok _ _ _ P0)
   ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity]) ltac:(lia) ltac:(lia)). }
 pose proof (sliced _ _ H _ _ q _ _ 0 _ Q C48 (width_ok _ _ _ C4)
   ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ C46)) ltac:(lia) ltac:(lia)) as Z.
 pose proof (fallback _ _ H _ _ _ _ C59 (width_of _ _ _ C57) (width_of _ _ _ P1) (width_of _ _ _ C48) Y Z) as A.
 pose proof (option_ _ _ H _ _ _ _ C66 (width_of _ _ _ C64) (width_of _ _ _ C59) ltac:(lia) ltac:(lia) A) as T.
 pose proof (option_ _ _ H _ _ _ _ C70 (width_of _ _ _ C68) (width_of _ _ _ C66) ltac:(lia) ltac:(lia) T) as R.
 pose proof (option_ _ _ H _ _ _ _ C71 (width_ok _ _ _ C2) (width_of _ _ _ C70) ltac:(lia) ltac:(lia) R) as X.
 rewrite <- C10. exact (sliced _ _ H _ _ q _ _ 8 _ Q C72 (width_ok _ _ _ C3)
   ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ C71)) ltac:(lia) X).
Qed.
End PipelineWriteParkState.
