From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutMatchFtqEdge HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqBus MatchFtqMask MatchFtqEdge.
From Huma Require Import HumaDutMatchDiagTrace HumaDutStq.
Import StqPack LoadLogic MatchFtq.
From Huma Require Import HumaDutCsrIrq HumaDutRobDoneGrant HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BMask HumaDutMatchF2BRead HumaDutMatchF2BEdge HumaDutMatchHold HumaDutMatchSource.
From Huma Require Import HumaDutFrontCount HumaDutFrontCountEdge HumaDutFrontOccupied HumaDutMatchDecodeBus HumaDutResetPropagate HumaDutResetEval HumaDutResetZero HumaDutExDivTrace HumaDutExDivZero.
Module FrontTail.
Import MatchDecodeBus.
Definition next st:=
 if flag st 89879 then 0
 else if flag st 236994 then (word st 236993 + 1) mod 64
 else (tail st+Z.b2z (MatchFtqBus.enabled st)) mod 64.
Lemma advance d st : observed d st ->
 good d st 6 (node 128563) ((tail st+Z.b2z (MatchFtqBus.enabled st)) mod 64).
Proof.
 intro H. destruct (PhysicalPc.get _ _ H 255825 6 862 1093 ltac:(vm_compute;auto)) as [X A].
 pose proof (tap_bit _ _ H 108082 360 183 ltac:(vm_compute;auto)) as B.
 assert (V:ev d st (join 6 1 (RV.lit 5 0) (node 108082))=value 6 (Z.b2z (MatchFtqBus.enabled st))).
 { unfold ev,join,RV.cast,node. cbn [evalExpr sfbits]. unfold PhysicalGuard.read in B.
   rewrite B. unfold MatchFtqBus.enabled. destruct (flag st 108082);reflexivity. }
 split;[apply Z.mod_pos_bound;lia|].
 apply (compute _ _ H 128563 6 361 594 (VExprBinOp VBinAdd (node 255825) (join 6 1 (RV.lit 5 0) (node 108082))) _ ltac:(vm_compute;reflexivity)).
 change (ev d st (node 255825)=value 6 (word st 255825)) in A.
 unfold ev,RV.resize,RV.cast in *. cbn [evalExpr] in *. rewrite A,V.
 set (y:=Z.b2z (MatchFtqBus.enabled st)).
 change (value 6 (Z.land (((word st 255825 mod 2^6 + y mod 2^6) mod 2^6) mod 2^6) (Z.ones 6))=value 6 ((word st 255825 + y) mod 2^6)).
 assert (Y:0<=y<2^6) by (unfold y;destruct (MatchFtqBus.enabled st);cbn;lia).
 rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y) by lia. reflexivity.
Qed.
Lemma recovery d st : observed d st ->
 good d st 6 (node 128539) ((word st 236993+1) mod 64).
Proof.
 intro H. destruct (PhysicalPc.get _ _ H 236993 6 849 1021 ltac:(vm_compute;auto)) as [X A].
 split;[apply Z.mod_pos_bound;lia|].
 apply (compute _ _ H 128539 6 13 444 (VExprBinOp VBinAdd (node 236993) (RV.lit 6 1)) _ ltac:(vm_compute;reflexivity)).
 unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in A. rewrite A.
 change (value 6 (Z.land (((word st 236993 mod 2^6 + 1) mod 2^6) mod 2^6) (Z.ones 6))=value 6 ((word st 236993 + 1) mod 2^6)).
 rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ X) by lia. reflexivity.
Qed.
Theorem update init env s j :
 DutTrace.legal init env s (S j) ->
 tail (fst (s (S j)))=if powered (env j) then next (fst (s j)) else 0.
Proof.
 intro L. destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [I D]]].
 set (st:=fst (s j)) in *.
 assert (T:row_at inputs 8 1707=Some (RV.Eqn 382303 6 false None (RV.resize 6 (RV.lit 1 0)))) by (vm_compute;reflexivity).
 destruct (D _ _ _ T) as [v [X V]].
 assert (U:good d st 6 (node 382303) v) by exact (conj X (eq_trans (I _ _ _ T) V)).
 destruct (D _ _ _ Retire.reset_row) as [z [Y Z]].
 change (0<=z<2) in Y. change (sfind 2 (env j)=value 1 z) in Z.
 assert (R:PhysicalGuard.read d st 2 (powered (env j))).
 { unfold powered,flag,word. rewrite Z. pose proof (eq_trans (I _ _ _ Retire.reset_row) Z) as K.
   assert (z=0 \/ z=1) as [-> | ->] by lia;exact K. }
 pose proof (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) as F.
 pose proof (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto)) as M.
 pose proof (mux _ _ H 332196 375 34 6 236994 (node 128539) (node 128563) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) M (recovery _ _ H) (advance _ _ H)) as B.
 pose proof (mux _ _ H 332198 378 477 6 89879 (node 382303) (node 332196) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) F U B) as C.
 assert (Zero:good d st 6 (RV.lit 6 0) 0) by (split;[lia|reflexivity]).
 pose proof (mux _ _ H 332200 380 642 6 89879 (RV.lit 6 0) (node 332198) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) F Zero C) as A.
 assert (G:good d st 6 (node 332200) (next st)) by (unfold next;destruct (flag st 89879);exact A).
 pose proof (mux _ _ H 332193 382 134 6 2 (node 332200) (RV.lit 6 0) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) R G Zero) as K.
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [J E]].
 refine (eq_trans _ (same _ _ _ _ _ K)).
 exact (Capture.capture _ _ _ J E 6 (Tap 255825 6 None 862 1093) (Tap 332193 6 None 382 134)
   ltac:(vm_compute;repeat constructor;discriminate)).
Qed.
End FrontTail.
