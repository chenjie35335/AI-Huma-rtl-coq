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


From Huma Require Import HumaDutPipelineLoadPaReason HumaDutPipelineLoadPaSave HumaDutPipelineLoadPaEarly HumaDutReadRoute HumaDutExLoadResponse HumaDutPc HumaDutStq HumaDutStqWrite HumaDutExLoadAgUpdate HumaDutEdge HumaDutNpcDeepLdKeep HumaDutNpcDeepLdState HumaDutLdOwnerPins.
Module PipelineLoadPaWake.
Import NpcDeepLdKeep PipelineLoadPaEarly PipelineLoadPaReason.
Definition valid st q:= clean (state st q) /\ (state st q=4 -> saved st q=0).
Lemma awakened d st q:observed d st -> routed d st -> 0<=q<64 ->
 flag st (id (wake (route q)))=true -> flag st (id (pin q 5%nat))=true -> flag st (id (pin q 9%nat))=false ->
 LdOwnerUpdate.allocated st q=false ->
 let x:=word st (id (data (route q))) in x=0 \/ x=5 \/ x=word st (id (earlier (route q))).
Proof.
 intros H U Q G F B Alloc x. unfold x.
 destruct (NpcDeepLdGate.valid _ Q) as (_&_&Link&_&_&_&_&_&E&A&_&_&_&_&W&K&_&_&R&J).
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

 rewrite (forced _ _ H _ _ _ _ U P21 (width_of _ _ _ W) (width_of _ _ _ P18) P22 G).
 rewrite (pmux _ _ H _ _ _ _ _ _ _ U P18
    (width_of _ _ _ (drive_ok _ _ _ _ P7)) (width_of _ _ _ (drive_ok _ _ _ _ P11)) P19
    (width_of _ _ _ P16) (width_ok _ _ _ P20) (width_of _ _ _ R) F B).
 rewrite (forced _ _ H _ _ _ _ U P16 (width_of _ _ _ W) (width_of _ _ _ P14) P17 G).
 rewrite (forced _ _ H _ _ _ _ U P14 (width_of _ _ _ (drive_ok _ _ _ _ P7)) (width_of _ _ _ P12) P15 F).

 pose proof (tap_bit _ _ H _ _ _ A) as T.
 change (flag st (Stq.id (LdOwnerPins.alloc (LdOwnerPins.route q)))=false) in Alloc.
 assert (A0:flag st (id (alloc g))=false) by now rewrite Link. rewrite A0 in T.
 rewrite (ExLoadResponse.conditional _ _ H _ 4 _ _ _ _ 5 _ ltac:(lia) P12
    (tap_bit _ _ H _ _ _ (width_ok _ _ _ P13)) ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ R))),
   (ExLoadResponse.conditional _ _ H _ 4 _ _ _ _ 0 _ ltac:(lia) R
    (tap_bit _ _ H _ _ _ (width_of _ _ _ K)) ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ J))),
   (ExLoadResponse.conditional _ _ H _ 4 _ _ _ _ 1 _ ltac:(lia) J
    T ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ E)).
 destruct (flag st (id (p 11%nat))),(flag st (id (kill g)));auto.
Qed.
Theorem step d st next q:observed d st -> routed d st -> DutEdge.updates d st next -> 0<=q<64 ->
 valid st q -> missing st q -> ExLoadAgUpdate.accepted st q=false -> LdOwnerUpdate.allocated st q=false ->
 state next q=NpcDeepLdFlush.value_in st q -> state next q<>0 -> valid next q.
Proof.
 intros H R U Q [C S] M A O V P.
 destruct (PipelineLoadPaEarly.early d st q H R Q C (fun T=>proj1 (M T))) as [B [L E]].
 rewrite A in E.
 assert (Y:clean (after st q)) by (unfold after;destruct (select st q);[now right;left|exact C]).
 assert (D:after st q=4 -> word st (id (pin q 1%nat))=0 /\ flag st (id (pin q 5%nat))=true /\ flag st (id (pin q 9%nat))=false)
   by (intros Z;exact (PipelineLoadPaReason.decode _ _ H q Q L M Z S)).
 assert (Z:state next q=2 \/ state next q=5 \/ state next q=after st q).
 { unfold NpcDeepLdFlush.value_in,NpcDeepLdFlush.waking in V. rewrite O,E in V.
   destruct (NpcDeepLdFlush.replay st q);[auto|].
   destruct (flag st (id (wake (route q)))) eqn:G.
   2:{ destruct (NpcDeepLdFlush.killed st q); [contradiction|auto]. }
   destruct (NpcDeepLdGate.valid _ Q) as (_&_&_&_&T&_&_&_&_&_&_&_&K&_&W&_).
   pose proof G as Wg. rewrite (ReadRoute.bit_value _ _ _ _ (logical d st H _ _ _ _ _ W (tap_bit _ _ H _ _ _ T) (tap_bit _ _ H _ _ _ (width_of _ _ _ K)))), B in G.
   pose proof (proj1 (Z.eqb_eq _ _) (proj1 (andb_prop _ _ G))) as G1.
   destruct (D G1) as [_ [F X]].
   pose proof (awakened d st q H R Q Wg F X O) as O1.
   cbv zeta in O1. rewrite E in O1. lia. }
 split;[unfold clean in *;lia|]. intros X.
 destruct (D ltac:(lia)) as [F [_ G]]. exact (PipelineLoadPaSave.stored _ _ H _ _ R U Q F G).
Qed.
End PipelineLoadPaWake.
