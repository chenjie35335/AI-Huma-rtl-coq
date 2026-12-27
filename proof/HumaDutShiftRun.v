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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExAlu HumaDutExAluTree HumaDutExAluLogic HumaDutExMulMask
 HumaDutExMulWinner HumaDutExMulResult HumaDutStatusBits.
From Huma Require Import HumaDutExAluAdd HumaDutExAluSelect HumaDutExAluCore HumaDutUpper.
From Huma Require Import HumaDutExImmediate HumaDutArbMerge.
From Huma Require Import HumaDutNpcNextCond HumaDutSeqCompare HumaDutReadTree.
From Huma Require Import HumaDutShiftRef HumaDutShiftBits.
From Huma Require Import HumaDutShiftPack.
From Huma Require Import HumaDutShiftInput HumaDutShiftLane HumaDutShiftFlip.
From Huma Require Import HumaDutShiftCore.
Module ShiftRun.
Import ShiftPack ShiftLane ShiftBits ExMulMask ExAluTree ExAluLogic StatusBits.
Lemma shrink x n : 0<=x<2^64 -> 0<=n<2^5 -> 0<=Z.shiftr x n<2^64.
Proof.
 intros X N. rewrite Z.shiftr_div_pow2 by lia.
 split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;[lia|]].
 assert (0<2^n) by lia. nia.
Qed.
Lemma bound st f n i : 0<=data st (collect (S n) f i)<2^(2^Z.of_nat n+2^Z.of_nat n).
Proof. cbn [collect data]. rewrite !ShiftPack.size. apply StatusBits.bound;lia. Qed.
Lemma run d st u r p c :
 observed d st -> Bus.routed d st -> ExAluLogic.wired u -> ExAluAdd.wired u r ->
 ShiftLane.wired u r p -> word st (id (ctrl u))=ShiftInput.command c ->
 data st (bank (after p))=ShiftRef.result c (ExImmediate.operand st (pa u)) (field (ExImmediate.operand st (pb u)) 0 5).
Proof.
 intros H I P Q W C.
 destruct (ShiftInput.inputs _ _ H _ _ _ _ I P Q W C) as [A [N E]].
 pose proof (ShiftCore.extend _ _ H _ _ _ _ W C) as B. rewrite A in B.
 destruct W as (_ & _ & _ & _ & V & _ & _ & _ & _ & _ & _ & _ & _ & D & F & _ & T & Y).
 set (n:=field (ExImmediate.operand st (pb u)) 0 5) in *.
 pose proof (payload _ _ H _ F) as G.
 assert (WS:width (arg p)=64) by (unfold arg,lo;cbn [width];rewrite width32;reflexivity).
 rewrite WS in G. destruct G as [G L].
 set (z:=data st (arg p)) in *.
 assert (R:Select.good d st 64 (op (shifted p)) (Z.shiftr z n)).
 { split;[exact (shrink _ _ G N)|]. apply (Frame.compute _ _ H _ _ _ _ _ _ D).
   apply Pack.resize_same;[lia|exact (shrink _ _ G N)|].
   unfold ev. cbn [evalExpr]. fold (ev d st). rewrite L,E.
   change (value 64 (Z.shiftr (z mod 2^64) (n mod 2^5))=value 64 (Z.shiftr z n)).
   now rewrite (Z.mod_small _ _ G),(Z.mod_small _ _ N). }
 pose proof (ExMulWinner.read_word _ _ H _ _ _ T R) as M.
 assert (O:0<=data st (bank (after p))<2^32).
 { exact (bound st (after p) 4 0). }
 refine (finish c _ n z _ (proj1 (ExImmediate.read _ _ H _ (proj1 P))) N O B _).
 intros i J. rewrite <- M. refine (ShiftFlip.read _ _ H _ _ 64 _ c ltac:(lia) T V _ Y i J).
 unfold ctlbit,signal,pick,ct,ReadZero.t. cbn [offset key]. rewrite C. destruct c;reflexivity.
Qed.
End ShiftRun.
