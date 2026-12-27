From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero Select.
From Huma Require Import HumaDutCapture.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchExtract HumaDutMatchFtqLogic HumaDutWbRobOrdinary.

From Huma Require Import HumaDutMatchPipeEdge.

From Huma Require Import HumaDutPc HumaDutCsrPathFlow.

From Huma Require Import HumaDutCsrPathDispatch HumaDutCsrPathIqSrcRead HumaDutStqFastTypeQBDTag.
From Huma Require Import HumaDutCsrPathIqEnRoute.
Module CsrPathIqOperandMask.
Import ReadZero MatchExtract CsrPathFlow CsrPathDispatch CsrPathIqEnRoute.
Definition clear k:=(k=?2)||(k=?1).
Definition enabled k a b:=if clear k then (0,0) else (Z.b2z (a=?1),Z.b2z (b=?1)).
Definition read st i:=
 (cut (word st (CsrPathIqSrcRead.enables i)) 1 1,cut (word st (CsrPathIqSrcRead.enables i)) 0 1).
Lemma select d st i : observed d st -> (i<8)%nat ->
 let k:=word st (ren Kind i) in read st i=enabled k (word st (id (hi i))) (word st (id (lo i))).
Proof.
 intros H I k.
 destruct (certify _ I) as (W&A&B&C&D&E&Y&Z0&_).
 destruct (PhysicalPc.get d st H _ _ _ _ W) as [P R].
 change (rd d st (ren Kind i)=value 5 k) in R. change (0<=k<2^5) in P.
 set (p:=pins i) in *. fold p in C,Z0.
 assert (J:PhysicalGuard.read d st (id (jump p)) (k=?2)).
 { apply (compute _ _ H _ _ _ _ _ _ A). unfold ev,op,node,RV.resize,RV.cast.
   cbn [evalExpr sfbits]. unfold rd in R. change (id (ty i)) with (ren Kind i). rewrite R.
   change (value 1 (Z.land ((Z.b2z ((k mod 2^5) =? 2) mod 2) mod 2) 1)=value 1 (Z.b2z (k=?2))).
   rewrite (Z.mod_small _ _ P). destruct (k=?2);reflexivity. }
 assert (K:PhysicalGuard.read d st (id (branch p)) (k=?1)).
 { apply (compute _ _ H _ _ _ _ _ _ B). unfold ev,op,node,RV.resize,RV.cast.
   cbn [evalExpr sfbits]. unfold rd in R. change (id (ty i)) with (ren Kind i). rewrite R.
   change (value 1 (Z.land ((Z.b2z ((k mod 2^5) =? 1) mod 2) mod 2) 1)=value 1 (Z.b2z (k=?1))).
   rewrite (Z.mod_small _ _ P). destruct (k=?1);reflexivity. }
 assert (M:PhysicalGuard.read d st (id (lane p)) (clear k)).
 { apply (compute _ _ H _ _ _ _ _ _ C). unfold ev,join,op,node,RV.resize,RV.cast.
   cbn [evalExpr sfbits]. unfold PhysicalGuard.read in J,K. unfold rd in J,K. rewrite J,K.
   unfold clear. destruct (k=?2),(k=?1);reflexivity. }
 destruct (CsrPathIqEnRoute.wires _ I) as [_ V].
 destruct (StqFastTypeQBDTag.pins _ I) as (T1&T2&_).
 pose proof (tap_bit _ _ H _ _ _ T1) as X1. pose proof (tap_bit _ _ H _ _ _ T2) as X2.
 set (a:=flag st (id (hi i))). set (b:=flag st (id (lo i))).
 assert (O:good d st 2 (op (dest i)) (if clear k then 0 else 2*Z.b2z a+Z.b2z b)).
 { split;[destruct (clear k),a,b;cbn;lia|].
   apply (compute _ _ H _ _ _ _ _ _ V).
   unfold ev,join,op,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read in M,X1,X2. fold p. unfold hi,lo. rewrite M,X1,X2.
   unfold hi in a. unfold lo in b. fold a b. destruct (clear k),a,b;reflexivity. }
 unfold read,enabled. change (CsrPathIqSrcRead.enables i) with (id (dest i)).
 rewrite (MatchFtqBus.same _ _ _ _ _ O).
 change ((word st (id (hi i))=?1)) with a. change ((word st (id (lo i))=?1)) with b.
 destruct (clear k),a,b;reflexivity.
Qed.
Definition decoded z:=enabled (cut z 109 5) (cut z 107 1) (cut z 106 1).
Lemma low i : (i<8)%nat -> MatchPipeEdge.r_ff 1 (id (lo i)) i 106.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma sent init env s t i:
 DutTrace.legal init env s (S t) -> (i<8)%nat ->
 read (fst(s(S t))) i=decoded (WbRobOrdinary.packet s t i).
Proof.
 intros L I. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (DutEdge.at_edge _ _ _ _ L) as [u [G U]].
 rewrite (select _ _ _ H I). unfold decoded. f_equal.
 - destruct (CsrPathFlow.layout Kind i I) as (_&_&_&_&_&_&FF). exact (Capture.capture _ _ _ G U _ _ _ FF).
 - rewrite (proj1 (CsrPathIqEnRoute.wires _ I)).
   destruct (En.layout En.Src i I) as (_&_&_&_&_&_&FF). exact (Capture.capture _ _ _ G U _ _ _ FF).
 - exact (Capture.capture _ _ _ G U _ _ _ (low _ I)).
Qed.
End CsrPathIqOperandMask.
