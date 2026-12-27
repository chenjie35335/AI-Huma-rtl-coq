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

From Huma Require Import HumaDutLoadCore.

Import LoadLogic.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcBankCheck.
From Huma Require Import HumaDutNpcDeepLdEval.
From Huma Require Import HumaDutNpcDeepLdWires.

From Huma Require Import HumaDutExLoadResponse HumaDutReadRoute.
Import ReadZero NpcBankCheck NpcDeepLdEval NpcDeepLdWires.
From Huma Require Import HumaNative HumaDutGuard HumaDutPipelineWriteParkPins HumaDutStore HumaDutPc.
Import NativeStore NpcDeepLdGate PipelineWriteParkPins.
Local Opaque NpcDeepLdGate.route NpcDeepLdWires.wires PipelineWriteParkPins.pin.

From Huma Require Import HumaDutBus HumaDutExLoadMux HumaDutPack HumaDutPipelineWriteParkLogic. Import Bus ReadZero NpcDeepLdWires NpcDeepLdGate PipelineWriteParkPins.
Module PipelineLoadWakeCtrl.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma decode q:0<=q<64 -> ~(flag st (id (pin q 5%nat))=true /\ flag st (id (pin q 9%nat))=true).
Proof.
 intros Q [L M].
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
 destruct (andb_prop _ _ D11) as [D10 P11].
 destruct (andb_prop _ _ D10) as [D9 P10].
 destruct (andb_prop _ _ D9) as [D8 P9].
 destruct (andb_prop _ _ D8) as [D7 P8].
 destruct (andb_prop _ _ D7) as [D6 P7].
 destruct (andb_prop _ _ D6) as [D5 P6].
 destruct (andb_prop _ _ D5) as [D4 P5].
 destruct (andb_prop _ _ D4) as [D3 P4].
 destruct (andb_prop _ _ D3) as [D2 P3].
 destruct (andb_prop _ _ D2) as [D1 _].
 destruct (andb_prop _ _ D1) as [P0 _].
 apply drive_ok in P3.
 apply drive_ok in P5.
 apply drive_ok in P6.
 apply drive_ok in P7.
 apply drive_ok in P8.
 apply drive_ok in P9.
 apply drive_ok in P10.
 apply drive_ok in P11.


 destruct (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ P3)) as [R Z].
 unfold rd in Z. set (x:=word st (id (p 1%nat))) in *.
 assert (X:x=0 \/ x=1 \/ x=2 \/ x=3 \/ x=4 \/ x=5 \/ x=6 \/ x=7) by lia.
 assert (B5:PhysicalGuard.read d st (id (p 3%nat)) (x=?4)).
 { apply (compute _ _ H _ _ _ _ _ _ P5). unfold eq3. unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite Z. destruct X as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];reflexivity. }
 assert (B6:PhysicalGuard.read d st (id (p 4%nat)) (x=?0)).
 { apply (compute _ _ H _ _ _ _ _ _ P6).  unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite Z. destruct X as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];reflexivity. }
 assert (B8:PhysicalGuard.read d st (id (p 6%nat)) (x=?3)).
 { apply (compute _ _ H _ _ _ _ _ _ P8). unfold eq3. unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite Z. destruct X as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];reflexivity. }
 assert (B9:PhysicalGuard.read d st (id (p 7%nat)) (x=?2)).
 { apply (compute _ _ H _ _ _ _ _ _ P9). unfold eq3. unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite Z. destruct X as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];reflexivity. }
 assert (B10:PhysicalGuard.read d st (id (p 8%nat)) (x=?1)).
 { apply (compute _ _ H _ _ _ _ _ _ P10). unfold eq3. unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite Z. destruct X as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];reflexivity. }

 assert (A:PhysicalGuard.read d st (id (p 5%nat)) ((x=?4)||(x=?0))).
 { apply (compute _ _ H _ _ _ _ _ _ P7). unfold ev,join,op,node,RV.resize,RV.cast. cbn [evalExpr].
   unfold PhysicalGuard.read in B5,B6. rewrite B5,B6. destruct (x=?4),(x=?0);reflexivity. }
 assert (B:PhysicalGuard.read d st (id (p 9%nat)) ((x=?3)||(x=?2)||(x=?1))).
 { apply (compute _ _ H _ _ _ _ _ _ P11). unfold ev,join,op,node,RV.resize,RV.cast. cbn [evalExpr].
   unfold PhysicalGuard.read in B8,B9,B10. rewrite B8,B9,B10. destruct (x=?3),(x=?2),(x=?1);reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ A) in L. rewrite (ReadRoute.bit_value _ _ _ _ B) in M.
 destruct X as [X|[X|[X|[X|[X|[X|[X|X]]]]]]];rewrite X in L,M;discriminate.
Qed.
Lemma pmux l a b u x y z:routed d st -> drives l 4 (choice a b u x y z) ->
 atwidth a 1 -> atwidth b 1 -> inputb u=true -> atwidth x 4 -> atwidth y 4 -> atwidth z 4 ->
 ~(flag st (id a)=true /\ flag st (id b)=true) -> word st (id l)=
 (if flag st (id a) then word st (id x) else if flag st (id b) then word st (id y) else word st (id z)).
Proof.
 intros U D A B I X Y Z C.
 pose proof (tap_bit _ _ H _ _ _ A) as F. 
 pose proof (tap_bit _ _ H _ _ _ B) as G. 
 destruct (PhysicalPc.get _ _ H _ _ _ _ X) as [R S0].
 destruct (PhysicalPc.get _ _ H _ _ _ _ Y) as [R1 S1].
 destruct (PhysicalPc.get _ _ H _ _ _ _ Z) as [R2 S2].
 destruct (U _ _ _ (input_ok _ I)) as [v T].
 apply (ExLoadMux.write _ _ H l _ _ (width_of _ _ _ D)).
 apply (compute _ _ H _ _ _ _ _ _ D). apply Pack.resize_same;[lia|destruct (flag st (id a)),(flag st (id b));assumption|].
 unfold choice,join,ev,RV.cast,op,node. cbn [evalExpr]. unfold rd in F,G,S0,S1,S2,T.
 rewrite F,G,S0,S1,S2,T. destruct (flag st (id a)),(flag st (id b));[exfalso;auto|reflexivity..].
Qed.
End Logic.
End PipelineLoadWakeCtrl.

