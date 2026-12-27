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
Module CsrPathResult.
Import ExMulWinner StatusBits.
Import ExMulMask.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation R := (rd d st).
Local Notation B := (PhysicalGuard.read d st).
Local Notation G := (Select.good d st 193).
Ltac step :=
  intros; unfold ev,RV.resize,RV.cast in *; cbn [evalExpr] in *;
  repeat match goal with
  | K : evalExpr _ _ _ _ _ _ = _ |- _ => progress rewrite K
  end; reflexivity.
Hypothesis C : flag st 52768=true.
Hypothesis A : flag st 52753=false.
Hypothesis M : flag st 56672=false.
Lemma granted : R 53194=value 3 4.
Proof.
 pose proof (tap_bit _ _ H 52753 296 93 ltac:(vm_compute;auto)) as V. rewrite A in V.
 pose proof (tap_bit _ _ H 56672 339 143 ltac:(vm_compute;auto)) as W. rewrite M in W.
 pose proof (tap_bit _ _ H 52768 296 94 ltac:(vm_compute;auto)) as Y. rewrite C in Y.
 pose proof (join_value d st 1 1 (node 52753) (node 56672) 0 0 ltac:(lia) ltac:(lia) V W) as Q.
 pose proof (join_value d st 1 2 (node 52768) _ 1 _
     ltac:(lia) ltac:(lia) Y Q) as X.
 assert (T:ExMul.network 3 (join 3 2 (node 52768) (join 2 1 (node 52753) (node 56672)))
    (L 53192 343 1) (L 53193 346 41) (L 53194 348 221)) by (vm_compute;repeat constructor).
 exact (ExMul.priority d st H _ _ _ _ _ _ 3 4 _ T X ltac:(step) ltac:(step) ltac:(step)).
Qed.
Lemma winner : word st 53201 = data st packet53200.
Proof.
 pose proof granted as P. unfold rd in P.
  assert (S0:ev d st (gate 53194 0) = value 1 (Z.b2z false)).
  { unfold ev,gate,node. cbn [evalExpr]. rewrite P. reflexivity. }
  pose proof (masked _ _ H 193 _ _ _ _ _ ltac:(lia) (expand193 d st) row53197 S0) as A0.
  assert (S1:ev d st (gate 53194 1) = value 1 (Z.b2z false)).
  { unfold ev,gate,node. cbn [evalExpr]. rewrite P. reflexivity. }
  pose proof (masked _ _ H 193 _ _ _ _ _ ltac:(lia) (expand193 d st) row53198 S1) as A1.
  assert (S2:ev d st (gate 53194 2) = value 1 (Z.b2z true)).
  { unfold ev,gate,node. cbn [evalExpr]. rewrite P. reflexivity. }
  pose proof (masked _ _ H 193 _ _ _ _ _ ltac:(lia) (expand193 d st) row53200 S2) as A2.
  pose proof (merge _ _ H 193 (L 53199 379 184) (L 53197 352 178) (L 53198 377 93) _ ltac:(lia)
    ltac:(vm_compute;reflexivity) A0 A1) as F.
  pose proof (ExAluArb.join_second _ _ H (L 53201 380 774) (L 53199 379 184) (L 53200 352 179) _
    ltac:(vm_compute;reflexivity) F A2) as J.
  exact (read_word _ _ H (L 53201 380 774) 193 _ ltac:(vm_compute;auto) J).
Qed.
Lemma tag_packed v y lo : 0<=y<2^7 ->
 field (parts (parts v (parts 0 y 39 7) 1 46) lo 47 146) 146 7=y.
Proof.
 intro Y. apply ExMulResult.field_ext;[lia|lia|exact Y|].
 intros i I. repeat ExMulResult.step_bit. f_equal;lia.
Qed.
Lemma tag_data v y lo : width v=1 -> width y=7 -> width lo=146 ->
 0<=data st y<2^7 ->
 field (data st (Cat (Cat v (Cat (Lit 39 0) y)) lo)) 146 7=data st y.
Proof.
 intros V Y Z. cbn [data width]. rewrite V,Y,Z. apply tag_packed.
Qed.
Lemma tag : field (word st 53201) 146 7=word st 236677.
Proof.
 rewrite winner. unfold packet53200.
 match goal with |- field (data _ (Cat _ ?lo)) _ _ = _ =>
   exact (tag_data (pin 52768 296 94 1) (pin 236677 849 705 7) lo eq_refl eq_refl eq_refl
    (proj1 (PhysicalPc.get d st H 236677 7 849 705 ltac:(vm_compute;auto)))) end.
Qed.
Lemma nonzero : word st 236677<>0 -> B 53422 true.
Proof.
 intro N.
 assert (Z0:B 53417 false).
 { apply (compute _ _ H 53417 1 7 543 (VExprUniOp VUniNot (node 236677)) _
      ltac:(vm_compute;reflexivity)).
   destruct (PhysicalPc.get _ _ H 236677 7 849 705 ltac:(vm_compute;auto)) as [R0 X].
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in X. rewrite X.
   change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (word st 236677 mod 2^7 =? 0)))) =
      value 1 0).
   rewrite (Z.mod_small _ _ R0),(proj2 (Z.eqb_neq _ _) N). reflexivity. }
 exact (RobGrant.logical_not d st H 53422 25 1057 53417 _ ltac:(vm_compute;reflexivity) Z0).
Qed.
Lemma bypass : word st 236677<>0 -> flag st 53436=true.
Proof.
 intro N. pose proof granted as P.
 assert (U:B 53202 true).
 { apply (Frame.compute _ _ H 53202 1 352 180
        (VExprUniOp VUniOr (join 3 2 (VExprPriSelectConstRange (node 53194)
           (RV.num 2) (RV.num 2)) (RV.lit 2 0))) 1 ltac:(vm_compute;reflexivity)).
   unfold ev,node,join,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in P. rewrite P. reflexivity. }
 pose proof (CsrIrq.lor _ _ H 53423 103 1121 53421 53422 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 53421 93 131 ltac:(vm_compute;auto)) (nonzero N)) as X.
 rewrite orb_true_r in X.
 pose proof (CsrIrq.land _ _ H 53424 296 937 52768 53423 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 52768 296 94 ltac:(vm_compute;auto)) X) as Y.
 rewrite C in Y. rewrite (ArbInteger.exact_select d st H 53436).
 change (flag st 53202 && flag st 53424 = true).
 now rewrite (ReadRoute.bit_value _ _ _ _ U),(ReadRoute.bit_value _ _ _ _ Y).
Qed.
Theorem value_out : field (word st 53201) 146 7<>0 -> word st 53437=word st 57202.
Proof.
 rewrite tag. intro N. pose proof (ArbExec.path d st ExMulResult.lane0
    (ArbExec.Route (ArbExec.packed 53201 380 774 146) (L 53437 382 261) (L 53436 355 257)
      ArbExec.bypass (ArbExec.packed 53201 380 774 160))
    H ltac:(vm_compute;repeat constructor;discriminate)) as Q.
 change (word st 53437 = if flag st 53436 then word st 57202 else field (word st 53201) 160 32) in Q.
 now rewrite (bypass N) in Q.
Qed.
End Run.
End CsrPathResult.
