From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutInput HumaDutRetire.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import Bus LoadLogic.

From Huma Require Import HumaDutRobDoneExecute.

From Huma Require Import HumaDutNpcDeepLaunch.

From Huma Require Import HumaDutRobDoneIssueData.

From Huma Require Import HumaDutNpcDeepRelay HumaDutRobDoneIssue HumaDutRobDoneExecute HumaDutInput
 HumaDutRetire.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutNpcDeepJalVerdict.

Module NpcDeepJalRelay.
Import RobExecute RobIssueData ArbBus RobIssue NpcDeepRelay.
Definition direction st (l:bool):=flag st (if l then 129992 else 129910).
Definition predicted st (l:bool):=word st (if l then 130040 else 129940).
Lemma route d st after l :
 observed d st -> DutEdge.updates d st after ->
 word st (address l)=val st (corrected l) -> flag st (issued l)=true ->
 flag after (key l 236626)=direction st l /\ word after (key l 236625)=predicted st l.
Proof.
 intros H U X Y.
 pose proof (proj1 (ready l)) as D.
 assert (A:register l 236626 224 1 /\ register l 236625 191 32)
   by (destruct l;vm_compute;repeat constructor;discriminate).
 destruct A as [F G]. split.
 - pose proof (fields _ _ _ _ H U X Y _ _ _ F ltac:(lia) ltac:(lia) ltac:(lia)) as Z0.
   unfold direction,flag. rewrite Z0. destruct l.
   + rewrite (slice d st _ 224 1 (Some (Tap 129992 1 None 342 283)) H D ltac:(lia) ltac:(lia)
       ltac:(rewrite fresh_width;lia) eq_refl). reflexivity.
   + rewrite (slice d st _ 224 1 (Some (Tap 129910 1 None 312 130)) H D ltac:(lia) ltac:(lia)
       ltac:(rewrite fresh_width;lia) eq_refl). reflexivity.
 - pose proof (fields _ _ _ _ H U X Y _ _ _ G ltac:(lia) ltac:(lia) ltac:(lia)) as Z0.
   destruct l.
   + exact (eq_trans Z0 (slice d st _ 191 32 (Some (Tap 130040 32 None 338 160)) H D ltac:(lia) ltac:(lia)
       ltac:(rewrite fresh_width;lia) eq_refl)).
   + exact (eq_trans Z0 (slice d st _ 191 32 (Some (Tap 129940 32 None 307 207)) H D ltac:(lia) ltac:(lia)
       ltac:(rewrite fresh_width;lia) eq_refl)).
Qed.
Theorem mismatch init env s k l :
 DutTrace.legal init env s (S k) -> candidate (fst(s(S k))) l=true ->
 let st:=fst(s k) in NpcDeepLaunch.opcode st l=0 -> src st l=false ->
 direction st l=false \/ predicted st l<>(pc st l+imm st l) mod 2^32.
Proof.
 intros L C st O S0.
 destruct (RobExecute.recent _ _ _ _ _ L C) as [R I].
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [g [G [A D]]].
 pose proof (driven g st _ _ _ _ true G (eq_trans (A _ _ _ Retire.reset_row) (proj2 R))
    (good_packet l) ltac:(destruct l;vm_compute;reflexivity) (eqn_addr l)) as X.
 destruct (route _ _ _ _ H U X I) as [P Q].
 destruct (unpack _ _ _ _ H U X I) as (J&E&_&B&Y&_).
 destruct (direction st l) eqn:T;[right|auto]. intro Z.
 destruct (Frame.at_edge _ _ _ _ L) as [e W].
 apply (Bool.diff_true_false). rewrite <-C.
 refine (NpcDeepJalVerdict.correct _ _ W l (eq_trans J O) (eq_trans E S0) _).
 unfold NpcDeepJalVerdict.prediction. split;[exact (eq_trans P T)|].
 rewrite B,Y. exact (eq_trans Q Z).
Qed.
End NpcDeepJalRelay.
