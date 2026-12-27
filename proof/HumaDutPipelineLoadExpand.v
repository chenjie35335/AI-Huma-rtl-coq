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
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutExLoadPort HumaStore.
From Huma Require Import HumaDutPipelineLoadExtract HumaDutPtwNextQuery HumaDutExLoadResponse HumaDutRobFlags.
From Huma Require Import HumaDutPipelineLoadExtend HumaDutPipelineWriteParkPins HumaDutNpcBankCheck HumaDutLoadHistory.
From Huma Require Import HumaDutPipelineLoadShifted.
From Huma Require Import HumaDutPipelineLoadExpandPins.
Module PipelineLoadExpand.
Import PipelineLoadShifted PipelineLoadExpandPins.
Definition f3 st p:=bitSlice (word st (id (meta p))) (off p) (off p+3).
Lemma fields x n:0<=n ->
 bitSlice x n (n+2)=bitSlice (bitSlice x n (n+3)) 0 2 /\
 bitSlice x (n+2) (n+2+1)=bitSlice (bitSlice x n (n+3)) 2 3.
Proof.
 intro N. unfold bitSlice. rewrite Z.shiftr_0_r,Z.shiftr_land,Z.shiftr_shiftr by lia.
 replace (n+2-n) with 2 by lia. replace (n+3-n) with 3 by lia.
 replace (n+2+1-(n+2)) with 1 by lia.
 rewrite <- !Z.land_assoc. split;reflexivity.
Qed.
Theorem operation d st p op:
 observed d st -> routed d st -> path p -> 0<=off p ->
 LoadHistory.loads op=true -> f3 st p=LoadHistory.funct3 op ->
 word st (id (result p))=PipelineLoadExtract.extract op (word st (id (arg p))).
Proof.
 intros H U P O K X. rewrite (issued d st H U _ P).
 destruct (fields (word st (id (meta p))) (off p) O) as [Y Z].
 unfold f3 in X. cbn [low high pick t key offset]. rewrite Y,Z,X.
 unfold LoadHistory.loads in K. rewrite !orb_true_iff,!Z.eqb_eq in K.
 destruct K as [<-|[<-|[<-|[<-| <-]]]];reflexivity.
Qed.
Lemma ports i:(14<=i<18)%nat -> path (forward i) /\ path (cache i).
Proof.
 intro I. pose proof checked as T. apply Forall_app in T as [F C].
 split;[apply (proj1 (Forall_forall _ _) F)|apply (proj1 (Forall_forall _ _) C)];apply in_map;apply in_seq;lia.
Qed.
Lemma shift d st l raw o x y:
 observed d st -> drives l 32 (VExprBinOp VBinShr raw (join 5 3 o (RV.lit 3 0))) ->
 Select.good d st 32 raw x -> Select.good d st 2 o y ->
 word st (id l)=Z.shiftr x (parts y 0 2 3) mod 2^32.
Proof.
 intros H D [M W] [N X].
 pose proof (join_value d st 2 3 _ (RV.lit 3 0) _ 0 ltac:(lia) ltac:(lia) X eq_refl) as B.
 apply (ExLoadMux.write _ _ H l _ _ (width_of _ _ _ D)).
 apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,RV.resize,RV.cast in *. cbn [evalExpr] in B |- *. replace (2+3) with 5 in B by reflexivity. rewrite B,W.
 set (u:=parts y 0 2 3).
 change (Sret (HMapBits (szBAnd (Build_SZ (Z.shiftr (x mod 2^32) (u mod 2^5)) 32 false) (Build_SZ (2^32-1) 32 false))) = value 32 (Z.shiftr x u mod 2^32)).
 assert (U:0<=u<2^5) by exact (ArbBus.range y 0 2 3 ltac:(lia) ltac:(lia)).
 rewrite (Z.mod_small _ _ M),(Z.mod_small _ _ U).
 assert (R:0<=Z.shiftr x u<2^32).
 { rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.pow_pos_nonneg 2 u ltac:(lia) ltac:(lia)).
   split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
 rewrite Pack.mask by lia. rewrite (Z.mod_small _ _ R). reflexivity.
Qed.
End PipelineLoadExpand.
