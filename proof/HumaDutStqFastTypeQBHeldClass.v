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
From Huma Require Import HumaDutExAlu HumaDutExMulProducer HumaDutExMulRetire
 HumaDutStatusBits HumaDutArbHistory HumaDutGprData HumaDutFetchLine HumaDutCsrEvent.
From Huma Require Import HumaDutExAluEnable HumaDutExAluIssue HumaDutExAluGpr HumaDutExMulPermit
 HumaDutExMulDispatch HumaDutExMulIssue HumaDutExMulMask HumaDutExAluPath3 HumaDutExAluExecute3.
From Huma Require Import HumaDutExAluDispatch0 HumaDutExAluDispatch1 HumaDutExAluDispatch2 HumaDutExAluDispatch3
 HumaDutExMulWinner HumaDutExMulResult HumaDutExMulCapture HumaDutCapture HumaDutStqWrite HumaDutArbKill HumaDutCsrIrq HumaDutExDiv HumaDutExDivWin HumaDutExMul HumaDutStqFastTypeQBHeldDecode HumaDutPack.
Module StqFastTypeQBHeldClass.
Import ExMulMask ExMulCapture ExMulDispatch StatusBits.

Import ExAluEnable StqFastTypeQBHeldDecode Pack.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma narrow z : szCastV (Build_SZ 1 32 false) (Build_SZ z (32*1) false) = Build_SZ (z mod 2^1) 1 false.
Proof. reflexivity. Qed.
Definition lane_bit x l := Z.shiftr x l mod 2^1.
Lemma shift a b z l :
  Select.good d st 32 a z -> Select.good d st 5 b l ->
  ev d st (RV.resize 1 (VExprBinOp VBinShr a (VExprBinOp VBinMul b (RV.num 1)))) = value 1 (lane_bit z l).
Proof.
  intros [B A] [I E]. unfold ev,RV.resize,RV.cast,lane_bit in *. cbn [evalExpr sfbits]. rewrite A,E.
  change (Sret (HMapBits (szBAnd
    (szCastV (Build_SZ 1 32 false)
      (Build_SZ (Z.shiftr (z mod 2^32) (((l mod 2^5)*1) mod 2^32)) (32*1) false))
    (Build_SZ (2^1-1) 1 false))) = value 1 (Z.shiftr z l mod 2^1)).
  rewrite (Z.mod_small _ _ B), (Z.mod_small _ _ I), (Z.mod_small (l*1) (2^32) ltac:(lia)),
    Z.mul_1_r,narrow by lia. rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity.
Qed.
Lemma alu p : wired p -> flag st (id (fire p))=true ->
 flag st (id (issue p))=true /\ 0<=which st p<32 /\ lane_bit 81794 (which st p)=1.
Proof.
 intros (T & I & _ & _ & _ & _ & A & B & _) F.
 pose proof (good_tap _ _ H 5 _ ltac:(lia) T) as V.
 assert (Q:rd d st (id (type_ok p))=value 1 (lane_bit 81794 (which st p))).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ A).
   exact (shift (RV.lit 32 81794) _ 81794 _ ltac:(split;[lia|reflexivity]) V). }
 destruct (bool1 (lane_bit 81794 (which st p)) ltac:(apply Z.mod_pos_bound;lia)) as [b E].
 rewrite E in Q. pose proof (logical _ _ H _ _ _ _ b B (tap_bit _ _ H _ _ _ I) Q) as Z.
 rewrite (ReadRoute.bit_value _ _ _ _ Z),andb_true_iff in F. destruct F as [P ->].
 exact (conj P (conj (proj1 V) E)).
Qed.
End Circuit.
Lemma bits x : 0<=x<32 -> lane_bit 81794 x=1 ->
 Z.land 16384 (hot x)=0 /\ Z.land 32768 (hot x)=0 /\ Z.land 64 (hot x)=0 /\ Z.land 16448 (hot x)=0.
Proof.
 intro B. assert (N:(Z.to_nat x<32)%nat) by lia. rewrite <- (Z2Nat.id x ltac:(lia)).
 generalize (Z.to_nat x) N. clear N. intros n Q.
 do 32 (destruct n as [|n];[vm_compute;intros;first [discriminate|repeat split;reflexivity]|]).
 lia.
Qed.
End StqFastTypeQBHeldClass.
