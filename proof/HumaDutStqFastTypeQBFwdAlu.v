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
From Huma Require Import HumaDutExMul HumaDutExMulMask HumaDutExMulWinner.
From Huma Require Import HumaDutExAluArb HumaDutRobDoneGrant HumaDutExMulResult HumaDutStatusBits HumaDutCsrIrq.
From Huma Require Import HumaDutCsrPathResult HumaDutCsrNormalData HumaDutCsrWrite HumaDutWbRobPacket HumaDutWbRob.
From Huma Require Import HumaDutCsrPathAllow HumaDutExAluWinner
 HumaDutExAluPath0 HumaDutExAluPath1 HumaDutExAluPath2 HumaDutExAluPath3 HumaDutExAluPath4 HumaDutExAluPath5.
Module StqFastTypeQBFwdAlu.
Import ExMulWinner StatusBits ExMulMask ExAluWinner.
Lemma mask0 d st : observed d st -> flag st 52753=true -> flag st 56672=false ->
  field (word st 53201) 113 32=word st 52754.
Proof.
  intros H M N.
  destruct (ExAluArb.grant0 _ _ H M N) as (P & B & S).
  pose proof (ExAluArb.winner _ _ H 53194 3 (L 53199 379 184) _ _ _ _ ltac:(auto)
     ExMulWinner.row53197 ExMulWinner.row53198 ltac:(vm_compute;reflexivity) P) as J.
  assert (F:ev d st (ExMulMask.gate 53194 2)=value 1 0).
  { unfold ev,ExMulMask.gate,node. cbn [evalExpr]. unfold rd in P. rewrite P. reflexivity. }
  pose proof (ExMulMask.masked _ _ H 193 _ _ _ _ false ltac:(lia) (expand193 d st) ExMulWinner.row53200 F) as Q.
  pose proof (merge _ _ H 193 (L 53201 380 774) (L 53199 379 184) (L 53200 352 179)
    _ ltac:(lia) ltac:(vm_compute;reflexivity) J Q) as R.
  pose proof (ExMulWinner.read_word _ _ H (L 53201 380 774) 193 _ ltac:(vm_compute;auto) R) as X.
  change (word st 53201=data st candidate0) in X.
  rewrite X. unfold candidate0,fmt.
  match goal with |- field (data _ (Cat ?a (Cat (Cat (Cat (Cat _ _) ?u) ?v) ?w))) _ _ = _ =>
   exact (proj1 (CsrPathAllow.bits (data st a) (word st 236560) (word st 52754) (data st u) (data st v) (data st w)
    (proj1 (PhysicalPc.get _ _ H 236560 1 849 588 ltac:(vm_compute;auto)))
    (proj1 (PhysicalPc.get _ _ H 52754 32 23 729 ltac:(vm_compute;auto))))) end.
Qed.
Lemma mask1 d st : observed d st -> flag st 52804=true -> flag st 56811=false ->
  field (word st 53210) 113 32=word st 52805.
Proof.
  intros H M N.
  destruct (ExAluArb.grant _ _ H (L 52804 296 96) (L 56811 315 301) (L 53204 322 698) (L 53205 325 124) (L 53206 329 394) (L 53207 322 699)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor)
    ltac:(vm_compute;reflexivity) M N) as [P B].
  assert (S:flag st 53439=false) by (rewrite (ArbInteger.exact_select _ _ H);reflexivity).
  pose proof (ExAluArb.winner _ _ H 53206 2 (L 53210 379 185) _ _ _ _ ltac:(auto)
     peer1 main1 ltac:(vm_compute;reflexivity) P) as J.
  pose proof (ExMulWinner.read_word _ _ H (L 53210 379 185) 193 _ ltac:(vm_compute;auto) J) as X.
  change (word st 53210=data st candidate1) in X.
  rewrite X. unfold candidate1,fmt.
  match goal with |- field (data _ (Cat ?a (Cat (Cat (Cat (Cat _ _) ?u) ?v) ?w))) _ _ = _ =>
   exact (proj1 (CsrPathAllow.bits (data st a) (word st 236734) (word st 52805) (data st u) (data st v) (data st w)
    (proj1 (PhysicalPc.get _ _ H 236734 1 849 762 ltac:(vm_compute;auto)))
    (proj1 (PhysicalPc.get _ _ H 52805 32 23 732 ltac:(vm_compute;auto))))) end.
Qed.
Lemma mask2 d st : observed d st -> flag st 52840=true -> flag st 56756=false ->
  field (word st 53218) 113 32=word st 52841.
Proof.
  intros H M N.
  destruct (ExAluArb.grant _ _ H (L 52840 296 98) (L 56756 339 154) (L 53211 343 4) (L 53213 346 53) (L 53214 348 232) (L 53215 343 5)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor)
    ltac:(vm_compute;reflexivity) M N) as [P B].
  assert (S:flag st 53443=false) by (rewrite (ArbInteger.exact_select _ _ H);reflexivity).
  pose proof (ExAluArb.winner _ _ H 53214 2 (L 53218 379 186) _ _ _ _ ltac:(auto)
     ExMulWinner.row53216 ExMulWinner.row53217 ltac:(vm_compute;reflexivity) P) as J.
  pose proof (ExMulWinner.read_word _ _ H (L 53218 379 186) 193 _ ltac:(vm_compute;auto) J) as X.
  change (word st 53218=data st candidate2) in X.
  rewrite X. unfold candidate2,fmt.
  match goal with |- field (data _ (Cat ?a (Cat (Cat (Cat (Cat _ _) ?u) ?v) ?w))) _ _ = _ =>
   exact (proj1 (CsrPathAllow.bits (data st a) (word st 236792) (word st 52841) (data st u) (data st v) (data st w)
    (proj1 (PhysicalPc.get _ _ H 236792 1 849 820 ltac:(vm_compute;auto)))
    (proj1 (PhysicalPc.get _ _ H 52841 32 23 734 ltac:(vm_compute;auto))))) end.
Qed.
Lemma mask3 d st : observed d st -> flag st 52877=true -> flag st 56890=false ->
  field (word st 53226) 113 32=word st 52878.
Proof.
  intros H M N.
  destruct (ExAluArb.grant _ _ H (L 52877 296 100) (L 56890 315 304) (L 53219 322 702) (L 53220 325 147) (L 53222 329 415) (L 53223 322 703)
    ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;repeat constructor)
    ltac:(vm_compute;reflexivity) M N) as [P B].
  assert (S:flag st 53446=false) by (rewrite (ArbInteger.exact_select _ _ H);reflexivity).
  pose proof (ExAluArb.winner _ _ H 53222 2 (L 53226 379 187) _ _ _ _ ltac:(auto)
     peer3 main3 ltac:(vm_compute;reflexivity) P) as J.
  pose proof (ExMulWinner.read_word _ _ H (L 53226 379 187) 193 _ ltac:(vm_compute;auto) J) as X.
  change (word st 53226=data st candidate3) in X.
  rewrite X. unfold candidate3,fmt.
  match goal with |- field (data _ (Cat ?a (Cat (Cat (Cat (Cat _ _) ?u) ?v) ?w))) _ _ = _ =>
   exact (proj1 (CsrPathAllow.bits (data st a) (word st 236850) (word st 52878) (data st u) (data st v) (data st w)
    (proj1 (PhysicalPc.get _ _ H 236850 1 849 878 ltac:(vm_compute;auto)))
    (proj1 (PhysicalPc.get _ _ H 52878 32 23 736 ltac:(vm_compute;auto))))) end.
Qed.
Lemma mask4 d st : observed d st -> flag st 52898=true ->
  field (word st 53232) 113 32=word st 52899.
Proof.
  intros H M.
  pose proof (winner _ _ H (L 52898 296 101) (L 53228 296 949) (L 53229 301 234) (L 53230 304 361) (L 53232 378 5) candidate4
    ltac:(vm_compute;repeat constructor) ltac:(vm_compute;auto)
    ltac:(vm_compute;repeat constructor;discriminate) M) as X.
  change (word st 53232=data st candidate4) in X.
  rewrite X. unfold candidate4,fmt.
  match goal with |- field (data _ (Cat ?a (Cat (Cat (Cat (Cat _ _) ?u) ?v) ?w))) _ _ = _ =>
   exact (proj1 (CsrPathAllow.bits (data st a) (word st 236879) (word st 52899) (data st u) (data st v) (data st w)
    (proj1 (PhysicalPc.get _ _ H 236879 1 849 907 ltac:(vm_compute;auto)))
    (proj1 (PhysicalPc.get _ _ H 52899 32 23 737 ltac:(vm_compute;auto))))) end.
Qed.
Lemma mask5 d st : observed d st -> flag st 52919=true ->
  field (word st 53237) 113 32=word st 52920.
Proof.
  intros H M.
  pose proof (winner _ _ H (L 52919 296 102) (L 53233 296 953) (L 53234 301 243) (L 53235 304 362) (L 53237 378 16) candidate5
    ltac:(vm_compute;repeat constructor) ltac:(vm_compute;auto)
    ltac:(vm_compute;repeat constructor;discriminate) M) as X.
  change (word st 53237=data st candidate5) in X.
  rewrite X. unfold candidate5,fmt.
  match goal with |- field (data _ (Cat ?a (Cat (Cat (Cat (Cat _ _) ?u) ?v) ?w))) _ _ = _ =>
   exact (proj1 (CsrPathAllow.bits (data st a) (word st 236270) (word st 52920) (data st u) (data st v) (data st w)
    (proj1 (PhysicalPc.get _ _ H 236270 1 849 298 ltac:(vm_compute;auto)))
    (proj1 (PhysicalPc.get _ _ H 52920 32 23 738 ltac:(vm_compute;auto))))) end.
Qed.
End StqFastTypeQBFwdAlu.
