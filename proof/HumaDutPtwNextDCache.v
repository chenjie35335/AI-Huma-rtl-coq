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
From Huma Require Import HumaDutStqPack HumaDutExLoadRob HumaDutLdTrace.
From Huma Require Import HumaDutPtwNextLineArray HumaDutWalkNext HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDport HumaDutPtwNextDrobCheck HumaDutPtwNextDrobStep
 HumaDutPtwNextDLayout HumaDutRobFlags.
Module PtwDCache.
Import Select PtwDrobCheck.
Record way:=Way {n:Z; result:link; under:link; mux_q:link; filler_a:link; filler_b:link}.
Definition ff q := L (PtwDLayout.bank (n q)) 846 (Z.to_nat (PtwDLayout.bank (n q)-231966)).
Definition mask m q := ReadZero.t m 64 (n q).
Definition head xs:=match xs with []=>RV.lit 130 0|q::_=>op (result q) end.
Definition stage f g c m q xs :=
 (0 <=? n q) && (n q <? 64) && widthb f (ff q) 130 &&
 inputb g (filler_a q) && inputb g (filler_b q) &&
 lineb f (result q) 130 false (VExprCond (op (PtwDport.enabled c)) (op (under q)) (op (filler_a q))) &&
 lineb f (under q) 130 false (VExprCond (op (PtwDport.bypass c)) (op (filler_b q)) (op (mux_q q))) &&
 lineb f (mux_q q) 130 false (VExprCond (tap_expr 1 (mask m q)) (op (ff q)) (head xs)).
Fixpoint check f g c m xs := match xs with []=>true | q::ss=>stage f g c m q ss && check f g c m ss end.
Definition top c xs := match xs with []=>false | q::_=>id (result q) =? id (PtwDport.cached c) end.
Definition valid f g c m xs:=widthb f m 64 && top c xs && check f g c m xs.
Lemma restore ps qs c m xs: valid (cache cells ps) (cache inputs qs) c m xs = valid cell ext c m xs.
Proof.
 unfold valid. f_equal.
 - unfold widthb,cell. now rewrite cache_ok.
 - induction xs as [|q ss IH];[reflexivity|]. cbn [check]. rewrite IH. f_equal.
   unfold stage,widthb,inputb,lineb,cell,ext. now rewrite !cache_ok.
Qed.
Fixpoint selected st m xs := match xs with []=>None|q::ss=>
 if pick st 1 (mask m q) =? 1 then Some (n q) else selected st m ss end.
Definition value_at st s:= match s with None=>0|Some q=>PtwDLayout.read st q end.
Section Run.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation B := (PhysicalGuard.read d st).
Local Notation G := (good d st 130).
Lemma select q m xs v : G (head xs) v -> atwidth (ff q) 130 -> proper 1 (mask m q) ->
 drives (mux_q q) 130 (VExprCond (tap_expr 1 (mask m q)) (op (ff q)) (head xs)) ->
 G (op (mux_q q)) (if pick st 1 (mask m q)=?1 then PtwDLayout.read st (n q) else v).
Proof.
  intros [W V] F P T.
  destruct (PhysicalPc.get _ _ H _ _ _ _ F) as [A D].
  change (0<=PtwDLayout.read st (n q)<2^130) in A.
  change (rd d st (id (ff q))=value 130 (PtwDLayout.read st (n q))) in D.
  pose proof (RobFlags.bit_at _ _ H _ P) as C.
  assert (M:0<=(if pick st 1 (mask m q) =? 1 then PtwDLayout.read st (n q) else v)<2^130)
    by (destruct (_ =? _);assumption).
  split;[exact M|]. apply (compute _ _ H _ _ _ _ _ _ T).
  apply Pack.resize_same; [lia|exact M|]. unfold ev. cbn [evalExpr]. fold (ev d st).
  rewrite C,V. unfold ev,op,node. cbn [evalExpr]. unfold rd in D. rewrite D.
  destruct (_ =? _);reflexivity.
Qed.
Lemma chain c m xs : B (id (PtwDport.enabled c)) true -> B (id (PtwDport.bypass c)) false ->
 atwidth m 64 -> check cell ext c m xs=true ->
 G (head xs) (value_at st (selected st m xs)).
Proof.
 intros E X M. induction xs as [|q ss IH];[intro;split;[change (0<=0<2^130);lia|reflexivity]|].
 cbn [check]. unfold stage at 1. rewrite !andb_true_iff,Z.leb_le,Z.ltb_lt.
 intros [[[[[[[[A B0] F] I] J] K] L] T] R].
 assert (P:proper 1 (mask m q)) by (split;[exact M|];cbn [mask ReadZero.t Bus.offset Bus.size];lia).
 pose proof (select _ _ _ _ (IH R) (size_ok _ _ F) P (line_ok _ _ _ _ _ T)) as D.
 pose proof (PtwDrobStep.inactive _ _ H U _ _ _ _ _ _ _ _ _ _ (line_ok _ _ _ _ _ L) ltac:(lia)
  (input_ok _ J) X D) as V.
 pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ (line_ok _ _ _ _ _ K) ltac:(lia)
  (proj1 V) E (proj2 V) (U _ _ _ (input_ok _ I))) as Y.
 cbn [selected]. destruct (pick st 1 (mask m q)=?1);exact (conj (proj1 V) Y).
Qed.
Lemma lookup c m xs : In c PtwDport.channels -> valid cell ext c m xs=true ->
 flag st (id (PtwDport.enabled c))=true -> flag st (id (PtwDport.bypass c))=false ->
 word st (id (PtwDport.cached c))=value_at st (selected st m xs).
Proof.
 unfold valid. rewrite !andb_true_iff. intros I [[M A] V] E X.
 destruct (proj1 (Forall_forall _ _) PtwDport.wiring _ I) as [P [Q _]].
 pose proof (tap_bit _ _ H _ _ _ P) as F. pose proof (tap_bit _ _ H _ _ _ Q) as D.
 rewrite E in F. rewrite X in D.
 pose proof (chain _ _ _ F D (size_ok _ _ M) V) as K.
 destruct xs;[discriminate|]. cbn [top] in A. apply Z.eqb_eq in A. rewrite <- A.
 exact (MatchFtqBus.same _ _ _ _ _ K).
Qed.
End Run.
End PtwDCache.
