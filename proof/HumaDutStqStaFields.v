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
From Huma Require Import HumaDutStqStaReg HumaDutStqDataHit.
Import StqStaReg.
From Huma Require Import HumaDutPipelineExec.
Module StqStaReplay.
Definition next_value st p f (b:bool) :=
  if b then if flag_of st (advance p) then sent st p f else prior st p f mod 2^(width f) else 0.
Lemma d_input d st p f b :
  observed d st -> cert p -> known f -> rd d st 2 = value 1 (Z.b2z b) ->
  cut (word st (id (next p))) (offset f) (width f) = next_value st p f b.
Proof.
  intros H (A & N & B & C & F & R & S & _) K I.
  destruct (PipelineExec.select_packet _ _ (advance p) (picked p) (next p)
    (issue p) (hold p) (packet p) 257 b H A B C F eq_refl eq_refl eq_refl ltac:(lia) R S I)
    as [V D]. rewrite D.
  destruct b;[|destruct K as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity].
  rewrite packet_value,V by assumption. unfold next_value.
  destruct (flag_of st (advance p));[apply issue_value|apply hold_value];assumption.
Qed.
Lemma latched d st after p f :
  observed d st -> DutEdge.updates d st after -> cert p -> known f ->
  prior after p f = cut (word st (id (next p))) (offset f) (width f).
Proof.
  intros H U C F. destruct (wiring _ _ C F) as (W & A & B & _ & R).
  destruct C as (_ & N & _).
  exact (PipelineExec.latch _ _ _ (next p) (flop p (number f)) 257 (offset f) (width f) H U
    W A B ltac:(lia) N R).
Qed.
Theorem step start env snapshots j p f :
  DutTrace.legal start env snapshots (S j) -> cert p -> known f ->
  prior (fst (snapshots (S j))) p f =
  next_value (fst (snapshots j)) p f (LoadLogic.flag (env j) 2).
Proof.
  intros L C K.
  exact (PipelineExec.step start env snapshots j (fun st=>prior st p f)
    (fun st=>cut (word st (id (next p))) (offset f) (width f)) (fun st=>next_value st p f) L
    (fun d st a H U=>latched d st a p f H U C K)
    (fun d st b H=>d_input d st p f b H C K)).
Qed.
Fixpoint replay (env:nat->State) (snapshots:nat->IFF) k p f :=
  match k with
  | O => prior (fst (snapshots O)) p f
  | S j => if LoadLogic.flag (env j) 2 then
    if flag_of (fst (snapshots j)) (advance p) then sent (fst (snapshots j)) p f
    else replay env snapshots j p f mod 2^(width f)
    else 0
  end.
Lemma on_trace start env snapshots k p f :
  DutTrace.legal start env snapshots k -> member_port p -> known f ->
  prior (fst (snapshots k)) p f = replay env snapshots k p f.
Proof.
  intros L I K. induction k as [|k IH];[reflexivity|].
  rewrite (step _ _ _ _ _ _ L (checked _ I) K). unfold next_value.
  now rewrite (IH (DutEdge.previous _ _ _ _ L)).
Qed.
Definition hit env snapshots k q p :=
  let st:=fst (snapshots k) in let v:=replay env snapshots k p in
  flag_of st (valid_id (src (source p))) && (v slot =? q) &&
   (v rob =? StqDataHit.rob st q) && Bool.eqb (v phase =? 1) (StqDataHit.phase st q).
Definition winner env snapshots k q :=
  if hit env snapshots k q p2 then Some p2 else if hit env snapshots k q p1 then Some p1
  else if hit env snapshots k q p0 then Some p0 else None.
Definition va env snapshots k p :=
  (replay env snapshots k p base + replay env snapshots k p disp) mod 2^32.
Lemma values start env snapshots k q p :
  DutTrace.legal start env snapshots k -> member_port p ->
  let st:=fst (snapshots k) in
  StqStaMux.hit st q (source p) = hit env snapshots k q p /\
  StqStaMux.val st (StqStaRows.func (source p)) = replay env snapshots k p size /\
  StqStaMux.val st (operand_id (src (source p))) = va env snapshots k p.
Proof.
  intros L I st. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  destruct (checked _ I) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A & B & C).
  pose proof (Tvec.sum d st H (id (operand_id (src (source p)))) (pg (operand_id (src (source p))))
    (ix (operand_id (src (source p)))) (ref (flop p 23)) (ref (flop p 13))
    (word st (id (flop p 23))) (word st (id (flop p 13))) C
    (StqWrite.full _ _ H (flop p 23) 32 ltac:(lia) A)
    (StqWrite.full _ _ H (flop p 13) 32 ltac:(lia) B)) as E.
  unfold hit,va. cbv zeta. unfold StqStaMux.val. fold st in E. rewrite E.
  assert (X:forall f, known f -> replay env snapshots k p f = prior st p f).
  { intros f K. symmetry. exact (on_trace _ _ _ _ _ _ L I K). }
  rewrite (X slot),(X rob),(X phase),(X size),(X base),(X disp) by (unfold known;cbn [In];repeat (first [solve [left;reflexivity]|right])).
  destruct I as [<-|[<-|[<-|[]]]];repeat split.
Qed.
End StqStaReplay.

