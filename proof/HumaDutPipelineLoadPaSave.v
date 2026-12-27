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

From Huma Require Import HumaDutExLoadResponse HumaDutExLoadMux HumaDutSelect HumaDutPack.
Import ReadZero NpcBankCheck NpcDeepLdEval NpcDeepLdWires.
From Huma Require Import HumaNative HumaDutPipelineWriteParkPins HumaDutStore HumaDutPc.
Import Select NativeStore NpcDeepLdGate PipelineWriteParkPins.
Local Opaque NpcDeepLdGate.route NpcDeepLdWires.wires PipelineWriteParkPins.pin.


From Huma Require Import HumaDutBus HumaDutFrame HumaDutArbBus HumaDutCapture HumaDutEdge HumaDutStqWrite HumaDutPipelineLoadPaReason HumaDutPipelineLoadPaReasonPins.
Module PipelineLoadPaSave.
Import Bus PipelineLoadPaReasonPins PipelineLoadPaReason.
Local Opaque loc.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma forced l a b u:routed d st -> drives l 3 (VExprCond (op a) (op b) (op u)) ->
 atwidth a 1 -> atwidth b 3 -> inputb u=true -> flag st (id a)=true ->
 word st (id l)=word st (id b).
Proof.
 intros U D A B I V. pose proof (tap_bit _ _ H _ _ _ A) as P. rewrite V in P.
 destruct (PhysicalPc.get _ _ H _ _ _ _ B) as [W Y].
 exact (ExLoadMux.write _ _ H l _ _ (width_of _ _ _ D)
   (Select.mux_value _ _ H _ _ _ _ _ _ _ _ D ltac:(lia) W P Y (U _ _ _ (input_ok _ I)))).
Qed.

Definition part l w:=Tap (id l) w None (ReadZero.page l) (idx l).
Definition bus l:=ArbBus.Cat
 (ArbBus.Cat (ArbBus.Wire 3 (part (l 3%nat) 3)) (ArbBus.Wire 6 (part (l 4%nat) 6)))
 (ArbBus.Cat (ArbBus.Wire 3 (part (l 5%nat) 3)) (ArbBus.Wire 2 (part (l 6%nat) 2))).
Lemma packed q:0<=q<64 -> let g:=NpcDeepLdGate.route q in let l:=loc q in
 word st (id (l 3%nat))=0 -> StqWrite.cut (word st (id (l 2%nat))) 11 3=0.
Proof.
 intros Q g l X. pose proof (PipelineLoadPaReasonPins.verified _ Q) as D.
 unfold PipelineLoadPaReasonPins.ok in D. cbv zeta in D. fold l g in D. rewrite !andb_true_iff in D.
 destruct D as [[[[[[[[[[[_ _] _] K] B] C] E] F] _] _] _] _].
 destruct (NpcDeepLdGate.valid _ Q) as (_&_&_&_&_&_&_&_&_&A&_).
 apply drive_ok in K,B. apply width_ok in C,E,F.
 assert (P:ArbBus.valid (bus l)).
 { pose proof (width_of _ _ _ B) as J.
   cbn [bus ArbBus.valid ArbBus.width]. repeat split;try lia;try assumption;try exact J;
   unfold proper;cbn [part key size offset page index];try lia. }
 pose proof (ArbBus.evaluate _ _ _ H P) as T.
 pose proof (ExLoadResponse.conditional _ _ H _ 14 _ _ _ _ 0 _ ltac:(lia) K (tap_bit _ _ H _ _ _ A)
     ltac:(split;[lia|reflexivity]) T) as U.
 rewrite U. fold g. destruct (flag st (id (alloc g)));[reflexivity|].
 rewrite (ArbBus.slice _ _ _ 11 3 (Some (part (l 3%nat) 3)) H P ltac:(lia) ltac:(lia)
      ltac:(cbn [bus ArbBus.width];lia) eq_refl). exact X.
Qed.
Lemma stored q after:routed d st -> DutEdge.updates d st after -> 0<=q<64 ->
 word st (id (pin q 1%nat))=0 -> flag st (id (pin q 9%nat))=false -> saved after q=0.
Proof.
 intros R U Q Y V. pose proof (PipelineLoadPaReasonPins.verified _ Q) as D.
 unfold PipelineLoadPaReasonPins.ok in D. cbv zeta in D.
 set (l:=loc q) in *. set (p:=pin q) in *. set (g:=NpcDeepLdGate.route q) in *.
 rewrite !andb_true_iff in D. destruct D as [[[[[[[[[[[_ _] _] _] B] _] _] _] C] E] F] J].
 apply drive_ok in B,C,E. apply width_ok in F.
 destruct (NpcDeepLdGate.valid _ Q) as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&W&_).
 pose proof (PipelineWriteParkPins.verified q Q) as M. unfold PipelineWriteParkPins.ok in M.
 cbv zeta in M. fold p in M. rewrite !andb_true_iff in M.
 destruct M as [[[[[[[[[[[[[[[[[[[[[[_ _] _] D3] _] _] _] _] _] _] _] D11] _] _] _] _] _] _] _] _] _] _] _].
 apply drive_ok in D3,D11.
 pose proof (width_of _ _ _ D3) as X.
 pose proof (Capture.capture _ _ _ H U _ _ _ (ff _ Q)) as Eq.
 change (saved after q=StqWrite.cut (word st (id (l 2%nat))) 11 3) in Eq.
 rewrite Eq. apply (packed _ Q). fold l g.
 rewrite (ExLoadResponse.conditional _ _ H _ 3 _ _ _ _ _ _ ltac:(lia) B
    (tap_bit _ _ H _ _ _ (width_of _ _ _ W)) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ C))
    (PhysicalPc.get _ _ H _ _ _ _ X)).
 fold g. destruct (flag st (id (wake g))) eqn:S;[|exact Y].
 rewrite (forced _ _ _ _ R C (width_of _ _ _ W) (width_of _ _ _ E) J S).
 rewrite (ExLoadResponse.conditional _ _ H _ 3 _ _ _ _ _ _ ltac:(lia) E
    (tap_bit _ _ H _ _ _ (width_of _ _ _ D11)) (PhysicalPc.get _ _ H _ _ _ _ F)
    (PhysicalPc.get _ _ H _ _ _ _ X)),V. exact Y.
Qed.
End Logic.
End PipelineLoadPaSave.
