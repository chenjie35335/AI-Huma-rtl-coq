From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcNextDirect HumaDutNpcNextIndirect HumaDutNpcNextField HumaDutNpcNextImm
  HumaDutStatusBits HumaDutExMulProduct HumaDutLoadHistory HumaDutPclenDecode HumaDutPclenIdu HumaDutMatchDecodeBus.
Module NpcDeepFormats.
Import ReadZero ArbBus StqWrite NpcNextDirect.
Definition insn st q := cut (word st (id q)) 11 32.
Definition piece q i w := Wire w (t q 43 (11+i)).
Definition fmt0 q := (Cat (piece q 12 20) (Zero 12)).
Definition fmt1 q := (Cat (Cat (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1))) (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1)))) (Cat (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1))) (Cat (Cat (piece q 12 8) (piece q 20 1)) (Cat (piece q 21 10) (Zero 1))))).
Definition fmt2 q := (Cat (Cat (piece q 31 1) (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1)))) (Cat (Cat (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1))) (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1)))) (Cat (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1))) (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 20 12)))))).
Definition fmt3 q := (Cat (Cat (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1))) (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1)))) (Cat (Cat (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1))) (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1)))) (Cat (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1))) (Cat (Cat (piece q 7 1) (piece q 25 6)) (Cat (piece q 8 4) (Zero 1)))))).
Definition fmt4 q := (Cat (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1)))) (Cat (Cat (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1))) (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1)))) (Cat (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 31 1) (piece q 31 1))) (Cat (Cat (piece q 31 1) (piece q 31 1)) (Cat (piece q 25 7) (piece q 7 5)))))).
Definition fmt5 q := (Cat (Zero 27) (piece q 15 5)).
Definition fmt6 q := (Cat (Zero 15) (Cat (piece q 2 5) (piece q 20 12))).
Lemma shapes q : atwidth q 43 -> valid (fmt0 q) /\ valid (fmt1 q) /\ valid (fmt2 q) /\
  valid (fmt3 q) /\ valid (fmt4 q) /\ valid (fmt5 q) /\ valid (fmt6 q).
Proof.
  intro T. cbn [fmt0 fmt1 fmt2 fmt3 fmt4 fmt5 fmt6 piece valid width].
  unfold proper. cbn [t Bus.offset Bus.size key Bus.page Bus.index].
  repeat first [assumption | split | lia].
Qed.
Lemma part st q i w : 0<=i -> 0<w -> i+w<=32 ->
  val st (piece q i w) = StatusBits.field (insn st q) i w.
Proof.
  intros I W X. symmetry. exact (MatchExtract.nested (word st (id q)) 11 32 i w ltac:(lia) I W X).
Qed.
Lemma append n m w s x : 0<n -> 0<m -> 0<w -> 0<=s<2 -> 0<=x<2^w ->
  parts (ext n s) (parts (ext m s) x m w) n (m+w) = parts (ext (n+m) s) x (n+m) w.
Proof.
  intros N M W S X.
  assert (B:forall a, 0<a -> 0<=ext a s<2^a).
  { intros a A. unfold ext. pose proof (Z.pow_pos_nonneg 2 a ltac:(lia) ltac:(lia)). destruct (s=?0);lia. }
  rewrite (ExMulProduct.parts_add _ _ n (m+w) ltac:(lia) ltac:(lia) (B _ N) (ArbBus.range (ext m s) x _ _ M W)).
  rewrite (ExMulProduct.parts_add _ _ m w ltac:(lia) ltac:(lia) (B _ M) X).
  rewrite (ExMulProduct.parts_add _ _ (n+m) w ltac:(lia) ltac:(lia) (B (n+m) ltac:(lia)) X).
  unfold ext. rewrite !Z.pow_add_r by lia. destruct (s=?0);ring.
Qed.
Lemma sign x : 0<=StatusBits.field x 31 1<2.
Proof. exact (bitSlice_bounds 31 32 x). Qed.
Lemma upper s n : 0<=s<2 -> n=19 \/ n=11 ->
 parts (ext n s) s n 1=ext (n+1) s.
Proof. intros S [->| ->];assert (s=0 \/ s=1) as [->| ->] by lia;reflexivity. Qed.
Ltac normalize fmt :=
  unfold fmt;cbn [val width]; repeat rewrite part by lia.
Lemma branch st q : val st (fmt3 q)=offset_b (insn st q).
Proof.
 normalize fmt3. unfold offset_b,NpcNextField.field. set (x:=insn st q).
 set (s:=StatusBits.field x 31 1). pose proof (sign x) as S. fold s in S.
 set (u:=parts (parts (StatusBits.field x 7 1) (StatusBits.field x 25 6) 1 6)
   (parts (StatusBits.field x 8 4) 0 4 1) 7 5).
 assert (U:0<=u<2^12) by (unfold u;exact (ArbBus.range _ _ 7 5 ltac:(lia) ltac:(lia))).
 rewrite (upper s 19 S (or_introl eq_refl)).
 replace (19+1) with (8+(8+4)) by reflexivity. replace 20 with (8+(8+4)) by reflexivity.
 rewrite <- (append 8 (8+4) 12 s u ltac:(lia) ltac:(lia) ltac:(lia) S U),
    <- (append 8 4 12 s u ltac:(lia) ltac:(lia) ltac:(lia) S U).
 assert (s=0 \/ s=1) as [->| ->] by lia;reflexivity.
Qed.
Lemma jump st q : val st (fmt1 q)=offset_j (insn st q).
Proof.
 normalize fmt1. unfold offset_j,NpcNextField.field. set (x:=insn st q).
 set (s:=StatusBits.field x 31 1). pose proof (sign x) as S. fold s in S.
 set (u:=parts (parts (StatusBits.field x 12 8) (StatusBits.field x 20 1) 8 1)
   (parts (StatusBits.field x 21 10) 0 10 1) 9 11).
 assert (U:0<=u<2^20) by (unfold u;exact (ArbBus.range _ _ 9 11 ltac:(lia) ltac:(lia))).
 rewrite (upper s 11 S (or_intror eq_refl)).
 replace (11+1) with (8+4) by reflexivity. replace 12 with (8+4) by reflexivity.
 rewrite <- (append 8 4 20 s u ltac:(lia) ltac:(lia) ltac:(lia) S U).
 assert (s=0 \/ s=1) as [->| ->] by lia;reflexivity.
Qed.
Lemma indirect st q : val st (fmt2 q)=NpcNextIndirect.immediate (insn st q).
Proof.
 normalize fmt2. unfold NpcNextIndirect.immediate,NpcNextIndirect.prefix,NpcNextField.field.
 set (x:=insn st q).
 pose proof (MatchExtract.nested x 20 12 11 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as E.
 change (bitSlice (StatusBits.field x 20 12) 11 12=StatusBits.field x 31 1) in E. rewrite E.
 set (s:=StatusBits.field x 31 1). pose proof (sign x) as S. fold s in S.
 set (u:=StatusBits.field x 20 12).
 assert (U:0<=u<2^12) by (exact (bitSlice_bounds 20 32 x)).
 replace (if s=?0 then 0 else 1048575) with (ext (5+(8+(4+(2+1)))) s) by reflexivity.
 replace 20 with (5+(8+(4+(2+1)))) by reflexivity.
 rewrite <- (append 5 (8+(4+(2+1))) 12 s u ltac:(lia) ltac:(lia) ltac:(lia) S U),
   <- (append 8 (4+(2+1)) 12 s u ltac:(lia) ltac:(lia) ltac:(lia) S U),
   <- (append 4 (2+1) 12 s u ltac:(lia) ltac:(lia) ltac:(lia) S U),
   <- (append 2 1 12 s u ltac:(lia) ltac:(lia) ltac:(lia) S U).
 assert (s=0 \/ s=1) as [->| ->] by lia;reflexivity.
Qed.
End NpcDeepFormats.
