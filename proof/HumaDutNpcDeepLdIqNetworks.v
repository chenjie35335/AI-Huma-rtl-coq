From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutStq.
Import Stq.

From Huma Require Import HumaDutReadZero HumaDutArbMerge HumaDutArbEnable.
Import ReadZero.
From Huma Require Import HumaDutStqDataPath HumaDutReadRoute.
Import StqDataPath.
From Huma Require Import HumaDutStqDataForward HumaDutStqDataMerge HumaDutStqDataLive.
Import StqDataMerge StqDataForward.
From Huma Require Import HumaDutCsrPathBypass HumaDutCsrIrq.
Import CsrPathBypass.
From Huma Require Import HumaDutWbRobMask HumaDutCsrPathBypassCache HumaDutResult HumaDutResultCheck HumaDutNpcDeepLdIqPrf.
From Huma Require Import HumaDutPrfBank HumaDutNpcDeepLdIqForwardPins.
Module NpcDeepLdIqNetworks.
Import NpcDeepLdIqForwardPins.
Local Lemma sound ps l w e :
 ResultCheck.drives_b (WbRobMask.cache ps) (port l) w e=true -> ReadZero.drives l w e.
Proof.
 unfold ResultCheck.drives_b,ReadZero.drives. rewrite WbRobMask.cache_ok.
 cbn [port Result.pg Result.id Result.ix].
 destruct (row_at cells _ _) as [[j v [] [a|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X]. now rewrite (ResultCheck.sound _ _ X).
Qed.
Lemma ok_lane r u : (u<8)%nat -> ok (WbRobMask.cache pages) r u=true.
Proof.
 intro U. pose proof checked as C. cbv zeta in C. rewrite forallb_forall in C.
 specialize (C u ltac:(apply in_seq;lia)). apply andb_true_iff in C. destruct r;tauto.
Qed.
Definition bus l:=Stq.Pin (id l) (ReadZero.page l) (idx l).
Lemma forward d st s k v p : observed d st -> proper 7 s ->
 test (WbRobMask.cache pages) s k v p=true ->
 let t:=pick st 7 s in
 LoadLogic.flag st (id k)=(late st t || StqDataForward.fast st t) /\
 word st (id v)=StqDataForward.bypass st t.
Proof.
 intros H R. unfold test. rewrite !andb_true_iff. intros [[[[[C D] E] F] G] J]. set (t:=pick st 7 s).
 apply CsrPathBypassCache.checked in C,D.
 apply sound in E,F,G,J.
 split.
 - pose proof (ArbEnable.tree d st _ _ (CsrPathBypass.marks _ _ H _ _ _ R delayed_ok C)
    ltac:(rewrite length_map;reflexivity)) as X.
   pose proof (tree27 d st _ _ (CsrPathBypass.marks _ _ H _ _ _ R live_ok D)
    ltac:(rewrite length_map;reflexivity)) as Y.
   assert (Fold : forall cs k, fold_right orb false (map (hit st k) cs) = existsb (hit st k) cs).
   { intros cs z. induction cs as [|c cs IH];[reflexivity|]. cbn [map fold_right existsb]. now rewrite IH. }
   rewrite Fold in X,Y.
   pose proof (reduce d st H _ _ (bus (a p)) _ X E) as P.
   pose proof (reduce d st H _ _ (bus (b p)) _ Y F) as Q.
   rewrite late_hit in P.
   change (LoadLogic.flag st (id (a p))=late st t) in P.
   change (LoadLogic.flag st (id (b p))=StqDataForward.fast st t) in Q.
   rewrite <-P,<-Q.
   exact (ReadRoute.bit_value d st _ _ (CsrIrq.lor d st H _ _ _ _ _ _ _
    G (LoadLogic.tap_bit _ _ H _ _ _ (width_of _ _ _ E))
    (LoadLogic.tap_bit _ _ H _ _ _ (width_of _ _ _ F)))).
 - assert (S: slow p <> []) by (intro B;rewrite B in C;exact C).
   assert (T: fast p <> []) by (intro B;rewrite B in D;exact D).
   pose proof (CsrPathBypass.sum _ _ H _ _ _ R delayed_ok C S) as X.
   pose proof (CsrPathBypass.sum _ _ H _ _ _ R live_ok D T) as Y.
   rewrite late_value in X. unfold StqDataForward.bypass. rewrite Z.lor_comm.
   exact (as_word d st v _ (ArbMerge.pair d st H v _ _ _ _ J X Y)).
Qed.
Definition read st t:=if late st t || StqDataForward.fast st t then StqDataForward.bypass st t else PrfBank.read st t.
Lemma port_data d st r u : observed d st -> (u<8)%nat ->
 NpcDeepLdIqPrf.source st r u=
 (if NpcDeepLdIqPrf.skip st r u then 0 else read st (NpcDeepLdIqPrf.tag st r u)).
Proof.
 intros H U.
 assert (R:proper 7 (source7 r u)).
 { split;[exact (proj1 (NpcDeepLdIqPrf.circuit r u U))|change (0<=NpcDeepLdIqPrf.offset7 r /\ NpcDeepLdIqPrf.offset7 r+7<=165 /\ 165<2^32);destruct r;cbn [NpcDeepLdIqPrf.offset7];lia]. }
 destruct (forward _ _ _ _ _ _ H R (ok_lane r u U)) as [B V].
 unfold NpcDeepLdIqPrf.source,read. unfold byp in B. unfold outp in V.
 rewrite B,V. reflexivity.
Qed.
Lemma data d st r u : observed d st -> (u<6)%nat ->
 NpcDeepLdIqPrf.source st r u=
 (if NpcDeepLdIqPrf.skip st r u then 0 else read st (NpcDeepLdIqPrf.tag st r u)).
Proof. intros H U. exact (port_data d st r u H ltac:(lia)). Qed.
End NpcDeepLdIqNetworks.
