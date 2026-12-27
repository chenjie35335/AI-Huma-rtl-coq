From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import Bus ReadZero Pack Select.

From Huma Require Import HumaDutRobFlags.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchFtqLogic HumaDutStqWrite.

From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeGate HumaDutStqFastTypeEval
 HumaDutStqFastTypePins.
From Huma Require Import HumaDutStqFastTypeQBWidthFlow HumaDutStqFastTypeQBWidthVector
 HumaDutReclaim.

Module StqFastTypeQBWidthDecode.
Import StqFastTypeQBWidthVector StqFastTypeTree StqFastTypeGate StqFastTypeQBWidthFlow.
Definition lane i := nth i [(ReadZero.L 135153 508 793);(ReadZero.L 137645 508 802);(ReadZero.L 140131 509 7);(ReadZero.L 142657 509 16);(ReadZero.L 145177 509 25);(ReadZero.L 147727 509 34);(ReadZero.L 150252 509 43);(ReadZero.L 152748 509 52)] (ReadZero.L 0 0 0).
Definition temp i := nth i [(ReadZero.L 134802 506 149);(ReadZero.L 137289 506 173);(ReadZero.L 139817 506 197);(ReadZero.L 142336 506 221);(ReadZero.L 144885 506 245);(ReadZero.L 147408 506 269);(ReadZero.L 149902 507 21);(ReadZero.L 152397 507 45)] (ReadZero.L 0 0 0).

Definition repeat3 v:=join 3 2 v (join 2 1 v v).
Lemma wiring i : (i<8)%nat -> let x:=StqFastTypePins.port i in
 id (queue x)=MatchDecodeBus.queue_key i /\ id (lane i)=StqFastTypeQBWidthFlow.raw i /\
 drives (temp i) 3 (VExprCond (tap_expr 1 (t (root (bits x)) 22 10)) (RV.lit 3 0) (tap_expr 3 (t (queue x) 43 23))) /\
 drives (lane i) 3 (band (op (temp i)) (repeat3 (op (valid x)))).
Proof. do 8 (destruct i;[intro;vm_compute;repeat constructor|]);lia. Qed.
Lemma raw_value d st i : observed d st -> (i<8)%nat ->
 let x:=StqFastTypePins.port i in plain (code st (queue x)) ->
 StqFastTypeEval.accepts st (queue x)=true ->
 StqWrite.cut (word st (id (lane i))) 0 3=pick st 3 (t (queue x) 43 23).
Proof.
 intros H I x P OK. destruct (wiring i I) as [_ [_ [Y D]]].
 destruct (StqFastTypePins.each i I) as [Q [T [A _]]].
 fold x in Q,T,D,A,Y.
 destruct (vector _ _ H _ Q _ T (pins _ I)) as [z [G F]].
 assert (U:atwidth (root (bits x)) 22).
 { destruct (bits x);cbn [tree root] in T |- *;
   [|destruct T as (_ & _ & _ & T)|destruct T as [_ [_ T]]];exact (width_of _ _ _ T). }
 pose proof (RobFlags.bit_at d st H (t (root (bits x)) 22 10)
   ltac:(split;[exact U|cbn [t offset size];lia])) as J.
 change (ev d st (tap_expr 1 (t (root (bits x)) 22 10))=value 1
    (Z.b2z (bitSlice (word st (id (root (bits x)))) 10 (10+1)=?1))) in J.
 specialize (F P). apply negb_true_iff in F.
 rewrite Reclaim.extract,(MatchFtqBus.same _ _ _ _ _ G),F in J by lia.
 set (q:=queue x) in *.
 assert (V:PhysicalGuard.read d st (id (valid x)) (StqFastTypeEval.accepts st q)).
 { destruct (good_tap d st H 1 (t q 43 10) ltac:(lia)
      ltac:(split;[exact Q|cbn [t offset size];lia])) as [K R].
   apply (compute _ _ H _ _ _ _ _ _ A). fold q.
   unfold ev,RV.resize,RV.cast,StqFastTypeEval.accepts in *. cbn [evalExpr sfbits]. rewrite R.
   destruct (bool1 _ K) as [b Z]. rewrite Z. destruct b;reflexivity. }

 rewrite OK in V.
 destruct (good_tap d st H 3 (t q 43 23) ltac:(lia)
    ltac:(split;[exact Q|cbn [t offset size];lia])) as [B R].
 set (u:=pick st 3 (t q 43 23)) in *.
 assert (C:rd d st (id (temp i))=value 3 u).
 { apply (compute _ _ H _ _ _ _ _ _ Y). apply Pack.resize_same;[lia|exact B|].
   unfold ev. cbn [evalExpr]. unfold ev in J,R. rewrite J,R. reflexivity. }
 assert (M:good d st 3 (op (lane i)) u).
 { split;[exact B|]. apply (compute _ _ H _ _ _ _ _ _ D). apply Pack.resize_same;[lia|exact B|].
   unfold ev,band,repeat3,op,join,node,RV.cast. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read in V. unfold rd,node in C. cbn [evalExpr] in C. rewrite C,V.
   change (value 3 (Z.land (u mod 2^3 mod 2^3) (Z.ones 3))=value 3 u).
   now rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ B) by lia. }
 rewrite StqWrite.cut_zero by lia. rewrite (MatchFtqBus.same _ _ _ _ _ M),(Z.mod_small _ _ B). reflexivity.
Qed.
End StqFastTypeQBWidthDecode.
