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
From Huma Require Import HumaDutReadZero HumaDutEdge.
Import Bus ReadZero Select.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchPipe HumaDutMatchExtract
 HumaDutMatchFtqLogic.

From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay.
From Huma Require Import HumaDutStqFastTypeTree HumaDutStqFastTypeEval HumaDutStqFastTypePins.

From Huma Require Import HumaDutMoveRaw HumaDutMoveFlow HumaDutMatchDecodeBus HumaDutMatchPipeEdge
 HumaDutMatchExtract.
From Huma Require Import HumaDutPipelineDut.
Module CsrPathIqZeroDecode.
Import StqFastTypeTree StqFastTypeEval MoveRaw.
Lemma read d st i:observed d st -> (i<8)%nat ->
 bitSlice (word st (MatchDecodeBus.queue_key i)) 26 31=0 -> word st (id (out (lane i)))=0.
Proof.
 intros H I. set (x:=StqFastTypePins.port i). set (q:=queue x).
 destruct (StqFastTypePins.each i I) as (Q & T & A & _).
 fold x q in Q,T,A. destruct (checked i I) as (M & D & _). fold x q in M,D.
 assert (U:atwidth (root (bits x)) 22).
 { destruct (bits x);cbn [tree root] in T |- *;
   [|destruct T as (_ & _ & _ & T)|destruct T as [_ [_ T]]];exact (width_of _ _ _ T). }
 assert (V:PhysicalGuard.read d st (id (valid x)) (accepts st q)).
 { destruct (good_tap d st H 1 (t q 43 10) ltac:(lia)
      ltac:(split;[exact Q|cbn [t offset size];lia])) as [K R].
   apply (compute _ _ H _ _ _ _ _ _ A). fold q.
   unfold ev,RV.resize,RV.cast,accepts in *. cbn [evalExpr sfbits]. rewrite R.
   destruct (bool1 _ K) as [b Z]. rewrite Z. destruct b;reflexivity. }
 assert (G:proper 1 (t (root (bits x)) 22 9)) by (split;[exact U|cbn [t offset size];lia]).
 destruct (good_tap d st H 5 (t q 43 26) ltac:(lia)
  ltac:(split;[exact Q|cbn [t offset size];lia])) as [B Y].
 intro E. rewrite <- (proj2 (proj2 (MoveRaw.checked i I))) in E.
 change (pick st 5 (t (queue (StqFastTypePins.port i)) 43 26)=0) in E.
 fold x q in E. rewrite E in Y.
 assert (R:ev d st (op (mid (lane i)))=value 6 0).
 { apply (compute _ _ H _ _ _ _ _ _ M).
   destruct (good_tap _ _ H 1 _ ltac:(lia) G) as [J J0].
   unfold ev,source_reg,join,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in J0,Y. rewrite J0,Y.
   destruct (bool1 _ J) as [c W]. rewrite W. destruct c;reflexivity. }
 assert (L:good d st 6 (op (out (lane i))) 0).
 { split;[lia|]. apply (compute _ _ H _ _ _ _ _ _ D).
   unfold ev,band,dup,op,join,node,RV.resize,RV.cast in *. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read in V. cbn [evalExpr] in R. rewrite R,V. destruct (accepts st q);reflexivity. }
 exact (MatchFtqBus.same _ _ _ _ _ L).
Qed.
Import MatchExtract MatchPipe MatchDecodeBus PipelineDut.
Definition safe x v:=bitSlice x 15 20=0 -> v=0.
Lemma raw_ok d st i : observed d st -> (i<8)%nat ->
 safe (fst (fst (queued st i))) (slice st (single (MoveFlow.raw i)) 6).
Proof.
 intros H I A. change (cut (bitSlice (word st (queue_key i)) 11 (11+32)) 15 5=0) in A.
 rewrite (nested _ 11 32 15 5 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) in A.
 change (cut (word st (MoveFlow.raw i)) 0 6=0). unfold MoveFlow.raw. now rewrite (read _ _ _ H I A).
Qed.
Lemma zero:safe 0 0. Proof. intros _;reflexivity. Qed.
Lemma decoded_ok init env s j i :
 DutTrace.legal init env s (S j) -> (i<8)%nat ->
 let st:=fst(s(S j)) in safe (fst (fst (decoded st i))) (MoveFlow.db st i).
Proof.
 intros L I. cbv zeta. pipeline_stage j L k Prev take_decode.
   rewrite (MoveFlow.latchD _ _ _ _ _ L I);
   pose proof (MatchPipeEdge.decode _ _ _ _ _ L I) as U;unfold MatchReplay.at_cycle in U;rewrite U.
 pipeline_cases Prev j Hold zero.
 - pose proof (DutEdge.previous _ _ _ _ L) as P.
   destruct (Frame.at_edge _ _ _ _ P) as [d H]. exact (raw_ok _ _ _ H I).
 - exact (Hold eq_refl).
Qed.
End CsrPathIqZeroDecode.
