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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRobMask HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobRetained
 HumaDutSqNextEntries HumaDutCapture
 HumaDutWbRobTail0 HumaDutWbRobTail1 HumaDutWbRobTail2 HumaDutWbRobTail3 HumaDutWbRobTail4 HumaDutWbRobTail5 HumaDutWbRobTail6 HumaDutWbRobTail7.
From Huma Require Import HumaDutGprOriginCert HumaDutStqWrite.
From Huma Require Import HumaDutGprPermitPins HumaDutWbRobPending HumaDutWbRob HumaDutWbRobCapture HumaDutMatchExtract.
Import WbRobMask WbRobRest.

From Huma Require Import HumaDutStqFastTypePfCert HumaDutWbRobStep HumaDutLoadAddress.
Module StqFastTypePfStep.
Import WbRob Select StqFastTypePfCert.
Local Notation net := (row_at cells).
Definition pf st src := match src with
 | Start q => word st (id (a (flags q)))
 | Next l => bitSlice (word st (id l)) 3 4 end.
Lemma bits x u v w z : 0<=x<2^3 -> 0<=u<2^1 -> 0<=v<2^1 -> 0<=w<2^1 -> 0<=z<2^1 ->
 bitSlice (parts x (parts (parts u v 1 1) (parts w z 1 1) 2 2) 3 4) 3 4 = u.
Proof.
 intros X U V W Zz. change (0<=x<8) in X.
 destruct (bool1 _ U) as [[] ->];destruct (bool1 _ V) as [[] ->];
 destruct (bool1 _ W) as [[] ->];destruct (bool1 _ Zz) as [[] ->];
 assert (E:x=Z.of_nat (Z.to_nat x)) by lia;
 assert (N:(Z.to_nat x<8)%nat) by lia;rewrite E;remember (Z.to_nat x) as i;
 do 8 (destruct i;[reflexivity|]);lia.
Qed.
Section Circuit.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st).
Lemma pack x y : atwidth x 3 -> four net y ->
 exists q, G 7 (union x y) q /\ bitSlice q 3 4 = word st (id (a y)).
Proof.
 intros X (A & B & C & D).
 pose proof (LoadAddress.combine d st 1 1 (op (a y)) (op (b y)) _ _ ltac:(lia) ltac:(lia)
    (PhysicalPc.get d st H _ _ _ _ A) (PhysicalPc.get d st H _ _ _ _ B)) as U.
 pose proof (LoadAddress.combine d st 1 1 (op (c y)) (op (e y)) _ _ ltac:(lia) ltac:(lia)
    (PhysicalPc.get d st H _ _ _ _ C) (PhysicalPc.get d st H _ _ _ _ D)) as V.
 pose proof (LoadAddress.combine d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) U V) as W.
 eexists. split; [exact (LoadAddress.combine d st 3 4 (op x) _ _ _ ltac:(lia) ltac:(lia)
    (PhysicalPc.get d st H _ _ _ _ X) W)|].
 apply bits;[exact (proj1 (PhysicalPc.get d st H _ _ _ _ X))|
 exact (proj1 (PhysicalPc.get d st H _ _ _ _ A))|exact (proj1 (PhysicalPc.get d st H _ _ _ _ B))|
 exact (proj1 (PhysicalPc.get d st H _ _ _ _ C))|exact (proj1 (PhysicalPc.get d st H _ _ _ _ D))].
Qed.
Lemma prev src : WbRobStep.ready src ->
 G 1 (operand src) (pf st src) /\
 exists q, G 7 (whole src) q /\ bitSlice q 3 4 = pf st src.
Proof.
 destruct src as [q|l].
 - intros [T F]. split;[exact (PhysicalPc.get d st H _ _ _ _ (proj1 F))|exact (pack _ _ T F)].
 - intro T. split.
   + exact (good_tap d st H 1 (t l 7 3) ltac:(lia) ltac:(split;[exact T|cbn;lia])).
   + exists (word st (id l)). split; [exact (PhysicalPc.get _ _ H _ _ _ _ T)|reflexivity].
Qed.
Lemma update src l : G 1 (operand src) (pf st src) -> drives l 1 (upd src) ->
 word st (id l) = pf st src.
Proof.
 intros [B V] D. assert (A : rd d st (id l) = value 1 (pf st src)).
 { apply (compute d st H _ _ _ _ _ _ D).
   unfold ev,upd,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in V. rewrite V.
   destruct (bool1 _ B) as [[] ->];reflexivity. }
 unfold word at 1. rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ D))) in A. rewrite A. reflexivity.
Qed.

Lemma step src s k p i : WbRobStep.ready src -> atwidth (cleared s) 3 -> four net (updated s) ->
 located p i k 1 ->
 drives (out s) 7 (VExprCond (node k) (union (cleared s) (updated s)) (whole src)) ->
 GprPermitFast.drives_b net (a (updated s)) 1 (upd src)=true ->
 pf st (Next (out s)) = pf st src.
Proof.
 intros R X F T D U.
 destruct (prev _ R) as [P [x [A B]]]. destruct (pack _ _ X F) as [y [C E]].
 rewrite (update _ _ P (GprPermitFast.drives_ok _ _ _ _ U)) in E.
 destruct (LoadLogic.mux d st H _ _ _ 7 _ _ _ _ _ _ D ltac:(lia) (tap_bit _ _ H _ _ _ T) C A) as [_ V].
 change (rd d st (id (out s)) = value 7 (if flag st k then y else x)) in V.
 rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ D))) in V.
 cbn [pf]. unfold word at 1. rewrite V. destruct (flag st k);assumption.
Qed.
Lemma prefix k src ws ss n ts :
 (n<128)%nat -> WbRobStep.ready src -> chain net n k src ws ss -> incl ws winners ->
 cert net src (ss ++ ts) = true ->
 pf st (WbRobPending.final_node src ss) = pf st src /\
 cert net (WbRobPending.final_node src ss) ts = true.
Proof.
 revert k src ss. induction ws as [|w ws IH];intros k src [|s ss] N R C W Zz;
 try contradiction;[exact (conj eq_refl Zz)|].
 destruct C as [(M & F & D) C]. apply andb_true_iff in Zz as [A B].
 destruct (IH (S k) (Next (out s)) ss N (width_of _ _ _ D) C (fun x I => W x (or_intror I)) B) as [J K].
 exact (conj (eq_trans J (step _ _ _ _ _ R (width_of _ _ _ M) F
   (WbRobStep.selector_width _ _ (W _ (or_introl eq_refl)) N) D A)) K).
Qed.
Lemma tail_path l us z : later net l us z -> atwidth l 7 ->
 cert net (Next l) (map WbRobRest.port us) = true ->
 pf st (Next z) = pf st (Next l).
Proof.
 revert l. induction us as [|u us IH];[intros l -> _ _;reflexivity|].
 intros l [(T & _ & M & F & D) C] R Zz. apply andb_true_iff in Zz as [A B].
 exact (eq_trans (IH _ C (width_of _ _ _ D) B)
   (step (Next l) (WbRobRest.port u) _ _ _ R (width_of _ _ _ M) F T D A)).
Qed.
Theorem retained n : (n<128)%nat ->
 bitSlice (word st (id (last7 (WbRobEdge.entry n)))) 3 4 = word st (StqFastTypePfCert.key n).
Proof.
 intro N. destruct (WbRobPending.physical _ N) as [[_ [A B]] C].
 destruct (StqFastTypePfCert.physical _ N) as [U V].
 assert (W:incl (rev winners) winners) by (intros w I;now apply in_rev).
 destruct (prefix O (Start (init (WbRobPending.entry n))) _ _ _ _ N (conj A B) C W V) as [J K].
 destruct (WbRobEdge.physical _ N) as [E [R [T _]]].
 unfold WbRobPending.endpoint in E. rewrite E in J,K. rewrite <- U.
 exact (eq_trans (tail_path _ _ _ T R K) J).
Qed.
End Circuit.
End StqFastTypePfStep.
