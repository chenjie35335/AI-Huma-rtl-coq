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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqDataRows HumaDutStqDataStage HumaDutStqDataReg
  HumaDutStqStaRows HumaDutStqStaMux HumaDutStqStaStage HumaDutRetire HumaDutTvec
  HumaDutStqStaExec0 HumaDutStqStaExec1 HumaDutStqStaExec2.
Import StqDataRows StqDataStage StqStaRows StqStaStage.
Module StqStaReg.
Record field := FieldInfo { number:Z; offset:Z; width:Z }.
Definition base := FieldInfo 23 152 32.
Definition disp := FieldInfo 13 63 32.
Definition size := FieldInfo 11 102 3.
Definition slot := FieldInfo 27 13 6.
Definition rob := FieldInfo 20 19 7.
Definition phase := FieldInfo 19 5 1.
Definition known f := In f [base;disp;size;slot;rob;phase].
Definition prior st p f := word st (id (flop p (number f))).
Definition sent st p f :=
  if number f =? 23 then word st (id (arg1 p)) mod 2^32
  else cut (word st (id (uop p))) (if offset f <? 26 then offset f else offset f+12) (width f).
Lemma checked p : member_port p -> cert p.
Proof.
  intros [<-|[<-|[<-|[]]]];[exact checked_sta0|exact checked_sta1|exact checked_sta2].
Qed.
Lemma wiring p f : cert p -> known f ->
  0<width f /\ 0<=offset f /\ offset f+width f<=257 /\
  (offset f+width f<=26 \/ 58<=offset f) /\ saved p (number f) (offset f) (width f).
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & A & B & C & D & E & F & _).
  intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
    cbn [number offset width base disp size slot rob phase];
    (split;[lia|split;[lia|split;[lia|split;[lia|assumption]]]]).
Qed.
Ltac fields :=
  cbv [contents len previous plain part read_field pick key Bus.offset];
  repeat (rewrite cut_split by lia;
    cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Z.double Z.succ_double Z.pred_double Pos.pred_double Pos.add Pos.add_carry Pos.succ]).
Lemma issue_value st p f : known f ->
  cut (contents st (issue p)) (offset f) (width f) = sent st p f.
Proof.
  intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
    cbn [number offset width base disp size slot rob phase]; unfold issue; fields.
  - apply cut_zero. lia.
  - exact (StqDataReg.nested (word st (id (uop p))) 38 82 37 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  - exact (StqDataReg.nested (word st (id (uop p))) 38 82 76 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  - exact (StqDataReg.nested (word st (id (uop p))) 0 26 13 6 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  - exact (StqDataReg.nested (word st (id (uop p))) 0 26 19 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  - exact (StqDataReg.nested (word st (id (uop p))) 0 26 5 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Lemma hold_value st p f : known f ->
  cut (contents st (hold p)) (offset f) (width f) = prior st p f mod 2^(width f).
Proof.
  intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
    cbn [number offset width base disp size slot rob phase]; unfold hold; fields; apply cut_zero;lia.
Qed.
Lemma packet_value st p f : known f ->
  cut (contents st (packet p)) (offset f) (width f) =
    cut (word st (id (picked p))) (offset f) (width f).
Proof.
  intros [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
    cbn [number offset width base disp size slot rob phase]; unfold packet; fields.
  - exact (StqDataReg.nested (word st (id (picked p))) 58 199 94 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  - exact (StqDataReg.nested (word st (id (picked p))) 58 199 5 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  - exact (StqDataReg.nested (word st (id (picked p))) 58 199 44 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  - exact (StqDataReg.nested (word st (id (picked p))) 0 26 13 6 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  - exact (StqDataReg.nested (word st (id (picked p))) 0 26 19 7 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  - exact (StqDataReg.nested (word st (id (picked p))) 0 26 5 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
End StqStaReg.
