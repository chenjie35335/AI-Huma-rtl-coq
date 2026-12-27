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
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqFields HumaDutNpcDeepFormats HumaDutNpcNextDirect HumaDutStatusBits HumaDutNpcNextField
 HumaDutArb HumaDutArbGate HumaDutNpcDeepIqBranch HumaDutNpc HumaDutCsrIrq HumaDutExMulMask.
Import ReadZero NpcDeepJalIqFields.
From Huma Require Import HumaDutNpcDeepJalIqPins HumaDutWbRobMask.
Import NpcDeepJalIqPins.
From Huma Require Import HumaDutNpcDeepJalIqCircuit.
Import NpcDeepJalIqCircuit.
From Huma Require Import HumaDutNpcDeepJalIqOffset HumaDutNpcDeepJalIqOrigin
 HumaDutNpcDeepJalIqTrace HumaDutNpcDeepJalIqGroup HumaDutMatchFront HumaDutWalkNextIqOrigin HumaDutWbRobRetained
 HumaDutNpcDeepJalPdControl HumaDutNpcDeepJalPdKind HumaDutNpcDeepJalPdVote HumaDutNpcDeepJalPdTarget HumaDutNpcDeepJalPdFirst
 HumaDutNpcDeepJalFifoBase HumaDutNpcDeepJalPath HumaDutNpcDeepJalFront HumaDutNpcDeepPickAssignment HumaDutRobDoneExecute
 HumaDutRobDoneEnqueue HumaDutGprOriginMatch HumaDutMatchExtract HumaDutMatchSource HumaDutStq HumaDutMatchDecodeBus.
Import MatchFront NpcDeepJalIqOrigin.
From Huma Require Import HumaDutNpcDeepJalIqClass HumaDutNpcDeepJalPdVector HumaDutReadRoute
 HumaDutNpcNextCond HumaDutRobDoneGrant HumaDutReclaim.
From Huma Require Import HumaDutNpcDeepJalFifoMux HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalFifoBits HumaDutNpcDeepJalFifoEdge
 HumaDutPclenFifoRead HumaDutMatchHold HumaDutPclenFifoBus HumaDutPclenFifoData HumaDutFrontValidPins.


From Huma Require Import HumaDutNpcDeepJalIqTruncate HumaDutNpcDeepJalIqHeld HumaDutFrontPacket.
From Huma Require Import HumaDutNpcDeepJalIqStop HumaDutNpcDeepJalIqKeep HumaDutFrontStage HumaDutNpcDeepJalIqForward.

From Huma Require Import HumaDutNpcDeepJalIqFirst HumaDutNpcDeepJalIbRank
 HumaDutNpcDeepJalWriteHistory HumaDutNpcDeepJalWriteBus HumaDutPclenRead.
From Huma Require Import HumaDutPipelineFrontDirection HumaDutPipelineFrontPrefix HumaDutPipelineFrontContiguous HumaDutNpcDeepJalIqAbsent HumaDutWalkNextIqLine HumaDutWalkNextBareGroup HumaDutReadTree HumaDutRobFlags.

From Huma Require Import HumaDutPipelineFrontSeqCounter HumaDutPipelineFrontSeqControl.
Module PipelineFrontSeqAddress.
Import PipelineFrontSeqCounter.
Definition upper k p n := Cat (Wire 26 (Tap k 32 (Some 6) p n)) (Zero 6).
Lemma masked d st k p n : observed d st -> located p n k 32 ->
 good d st 32 (expr (upper k p n)) (word st k/64*64).
Proof.
 intros H T. pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ T)) as B.
 assert (V:ArbBus.valid (upper k p n)).
 { unfold upper. cbn [ArbBus.valid ArbBus.width]. unfold proper. cbn [Bus.offset Bus.size Bus.key Bus.page Bus.index]. repeat split;try lia;exact T. }
 pose proof (ArbBus.evaluate _ _ _ H V) as M.
 change (good d st 32 (expr (upper k p n)) (parts (bitSlice (word st k) 6 32) 0 26 6)) in M.
 unfold parts in M. rewrite Z.lor_0_r,Z.shiftl_mul_pow2,bitSlice_alt in M by lia.
 unfold bitSlice' in M.
 change (0<=word st k<4294967296) in B. assert (W:0<=word st k/64<67108864) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia). change (0<=word st k/64<2^26) in W.
 change (good d st 32 (expr (upper k p n)) ((word st k/64 mod 2^26 mod 2^26)*64)) in M.
 now rewrite !(Z.mod_small _ _ W) in M.
Qed.
Lemma adjust a n: 0<=a<2^32 -> 0<n<=32 -> a mod 64+n<=64 ->
 let z:=(a+n) mod 2^32 in
 (if negb (z/64*64=?a/64*64) then z/64*64 else z)=z.
Proof.
 intros A B C z. destruct (z/64*64=?a/64*64) eqn:G;[reflexivity|]. apply Z.eqb_neq in G.
 pose proof (Z.div_mod a 64 ltac:(lia)) as P. pose proof (Z.mod_pos_bound a 64 ltac:(lia)) as Q. change (0<=a<4294967296) in A. assert (R:a mod 64+n=64).
 { destruct (Z.eq_dec (a mod 64+n) 64);[assumption|].
   assert (Z0:z=a+n) by (apply Z.mod_small;lia).
   assert (Z1:z/64=a/64) by (symmetry;apply Z.div_unique with (r:=a mod 64+n);lia). congruence. }
 pose proof (Z.div_mod (a+n) (2^32) ltac:(lia)) as W. fold z in W.
 assert (F:z mod 64=0) by (symmetry;apply Z.mod_unique with (q:=a/64+1-67108864*((a+n)/2^32));lia).
 change (z/64*64=z). pose proof (Z.div_mod z 64 ltac:(lia)). lia.
Qed.
Section State.
Variables d st:State.
Hypothesis H:observed d st.
Lemma increment n : 0<n<=32 -> rd d st 160390=value 7 n ->
 word st 160391=(word st 160128+n) mod 2^32.
Proof.
 intros N V. destruct (PhysicalPc.get _ _ H 160128 32 483 720 ltac:(vm_compute;auto)) as [X A].
 apply (MatchFtqBus.same d st _ 32). split;[apply Z.mod_pos_bound;lia|].
 apply (compute _ _ H 160391 32 511 58 (VExprBinOp VBinAdd (node 160128) (join 32 7 (RV.lit 25 0) (node 160390))) _ ltac:(vm_compute;reflexivity)).
 set (b:=Cat (Zero 25) (Wire 7 (Tap 160390 7 None 508 714))).
 pose proof (ArbBus.evaluate d st b H ltac:(vm_compute;repeat constructor;discriminate)) as E.
 assert (Q:word st 160390=n) by (apply (MatchFtqBus.same d st _ 7);split;[lia|exact V]).
 change (good d st 32 (expr b) (parts 0 (word st 160390) 25 7)) in E.
 unfold parts in E. rewrite Q,(Z.mod_small n (2^7)) in E by lia.
 change (good d st 32 (expr b) n) in E.
 change (ev d st (RV.resize 32 (VExprBinOp VBinAdd (node 160128) (expr b)))=value 32 ((word st 160128+n) mod 2^32)).
 unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite (proj2 E). unfold ev,node. cbn [evalExpr]. unfold rd in A. rewrite A.
 change (value 32 (Z.land (((word st 160128 mod 2^32+n mod 2^32) mod 2^32) mod 2^32) (Z.ones 32))=value 32 ((word st 160128+n) mod 2^32)).
 rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small n (2^32)) by lia. reflexivity.
Qed.
Lemma result n : 0<n<=32 -> rd d st 160390=value 7 n -> 
 let a:=word st 160128 in let z:=(a+n) mod 2^32 in
 word st 160393=if a mod 64+n<=?64 then z else z/64*64.
Proof.
 intros N V a z.
 pose proof (masked d st 160391 511 58 H ltac:(vm_compute;auto)) as A.
 pose proof (masked d st 160128 483 720 H ltac:(vm_compute;auto)) as B.
 set (x:=word st 160391/64*64) in *. set (y:=word st 160128/64*64) in *.
 assert (D:PhysicalGuard.read d st 160392 (negb (x=?y))).
 { apply (compute _ _ H 160392 1 513 141 (VExprBinOp VBinNEq (expr (upper 160391 511 58)) (expr (upper 160128 483 720))) _ ltac:(vm_compute;reflexivity)).
   destruct A as [X E]. destruct B as [Y G].
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in E,G. rewrite E,G.
   change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb ((x mod 2^32) =? (y mod 2^32)))))) =
    value 1 (Z.b2z (negb (x =? y)))).
   rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). destruct (x =? y); reflexivity. }
 pose proof (PhysicalPc.get _ _ H 160391 32 511 58 ltac:(vm_compute;auto)) as W.
 rewrite (MatchFtqBus.same _ _ _ _ _ (mux d st H 160393 517 159 32 160392 (expr (upper 160391 511 58)) (node 160391) _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) D A W)).
 unfold x,y. rewrite (increment _ N V).
 pose proof (proj1 (PhysicalPc.get _ _ H 160128 32 483 720 ltac:(vm_compute;auto))) as G. fold a in G.
 destruct (a mod 64+n<=?64) eqn:W0.
 - exact (adjust _ _ G N (proj1 (Z.leb_le _ _) W0)).
 - apply Z.leb_gt in W0. fold a z. destruct (z/64*64=?a/64*64) eqn:E;[|reflexivity].
   apply Z.eqb_eq in E. pose proof (Z.div_mod a 64 ltac:(lia)).
   pose proof (Z.div_mod z 64 ltac:(lia)). pose proof (Z.mod_pos_bound z 64 ltac:(lia)).
   pose proof (Z.mod_pos_bound a 64 ltac:(lia)).
   destruct (Z_lt_ge_dec (a+n) (2^32)).
   + assert (z=a+n) by (apply Z.mod_small;lia). lia.
   + assert (z=a+n-2^32) by (symmetry;apply Z.mod_unique with (q:=1);lia). lia.
Qed.
End State.
End PipelineFrontSeqAddress.
