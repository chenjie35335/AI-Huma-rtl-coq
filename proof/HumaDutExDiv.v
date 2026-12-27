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
From Huma Require Import HumaDutReadRoute HumaDutArbKill HumaDivControl.
Module ExDiv.
Module DC := DivControl.
Record lane := Lane {
 busy:link; cnt:link; kill:link; en:link; winner:link;
 alive:link; survive:link; finished:link; done:link; idle:link; accept:link;
 pop:link; unfinished:link; run:link; keepbusy:link; remain:link; busy_d:link;
 decr:link; sat:link; cnt_d:link; cnt_in:link; busy_in:link }.
Definition checks c :=
 atwidth (busy c) 1 /\ atwidth (cnt c) 4 /\ atwidth (kill c) 1 /\ atwidth (en c) 1 /\
 proper 1 (t (winner c) 2 0) /\
 drives (alive c) 1 (not5 (op (kill c))) /\
 drives (survive c) 1 (la (op (busy c)) (op (alive c))) /\
 drives (finished c) 1 (not5 (op (cnt c))) /\
 drives (done c) 1 (la (op (survive c)) (op (finished c))) /\
 drives (idle c) 1 (not5 (op (survive c))) /\
 drives (accept c) 1 (la (op (en c)) (op (idle c))) /\
 drives (pop c) 1 (la (tap_expr 1 (t (winner c) 2 0)) (op (done c))) /\
 drives (unfinished c) 1 (not5 (op (finished c))) /\
 drives (run c) 1 (la (op (survive c)) (op (unfinished c))) /\
 drives (keepbusy c) 1 (not5 (op (pop c))) /\
 drives (remain c) 1 (la (op (survive c)) (op (keepbusy c))) /\
 drives (busy_d c) 1 (VExprBinOp VBinLOr (op (accept c)) (op (remain c))) /\
 drives (decr c) 4 (VExprBinOp VBinSub (op (cnt c)) (RV.lit 4 1)) /\
 drives (sat c) 4 (VExprCond (op (finished c)) (RV.lit 4 0) (op (decr c))) /\
 drives (cnt_d c) 4 (VExprCond (op (accept c)) (RV.lit 4 15) (op (sat c))) /\
 drives (cnt_in c) 4 (keep 4 (op (cnt_d c))) /\
 drives (busy_in c) 1 (keep 1 (op (busy_d c))) /\
 saves (cnt c) 4 (cnt_in c) /\ saves (busy c) 1 (busy_in c).
Definition lane0 := Lane
  (L 236917 849 945)
  (L 236918 849 946)
  (L 56807 302 507)
  (L 52789 296 95)
  (L 53206 329 394)
  (L 56808 306 223)
  (L 56809 309 12)
  (L 56810 8 878)
  (L 56811 315 301)
  (L 56812 315 302)
  (L 56813 322 700)
  (L 56814 333 396)
  (L 56815 32 405)
  (L 56816 315 303)
  (L 56819 339 157)
  (L 56820 343 8)
  (L 56821 346 55)
  (L 56822 8 879)
  (L 56823 32 406)
  (L 56824 325 126)
  (L 324032 329 395)
  (L 324033 348 234).
Lemma checked0 : checks lane0.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition lane1 := Lane
  (L 236930 849 958)
  (L 236931 849 959)
  (L 56886 302 508)
  (L 52861 296 99)
  (L 53222 329 415)
  (L 56887 306 224)
  (L 56888 309 13)
  (L 56889 8 884)
  (L 56890 315 304)
  (L 56892 315 305)
  (L 56893 322 704)
  (L 56894 334 2)
  (L 56895 32 411)
  (L 56896 315 306)
  (L 56899 339 162)
  (L 56900 343 13)
  (L 56901 346 58)
  (L 56902 8 885)
  (L 56903 32 412)
  (L 56904 325 149)
  (L 323945 329 416)
  (L 323946 348 237).
Lemma checked1 : checks lane1.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition state st c pay data := DC.Reg (flag st (id (busy c))) (Z.to_nat (word st (id (cnt c)))) pay data.
Definition drive st c r u := DC.Drive r (flag st (id (en c)))
 (pick st 1 (t (winner c) 2 0) =? 1) (flag st (id (kill c))) u.
Section Gates.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma disj a b k x y : drives k 1 (VExprBinOp VBinLOr (op a) (op b)) ->
 B (id a) x -> B (id b) y -> B (id k) (x || y).
Proof.
 intros T A C. apply (compute _ _ H _ _ _ _ _ _ T).
 unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in A,C.
 rewrite A,C. destruct x,y;reflexivity.
Qed.
Lemma countdown l f m s t g z :
 atwidth l 4 -> drives f 1 (not5 (op l)) ->
 drives m 4 (VExprBinOp VBinSub (op l) (RV.lit 4 1)) ->
 drives s 4 (VExprCond (op f) (RV.lit 4 0) (op m)) ->
 drives t 4 (VExprCond (op g) (RV.lit 4 15) (op s)) ->
 B (id g) z ->
 let n := Z.to_nat (word st (id l)) in
 B (id f) (Nat.eqb n 0) /\ rd d st (id t) = value 4 (Z.of_nat (if z then 15%nat else Nat.pred n)).
Proof.
 intros L F M S T G n.
 destruct (PhysicalPc.get _ _ H _ _ _ _ L) as [W V].
 assert (R:word st (id l)=Z.of_nat n) by (unfold n;lia).
 assert (P:(n<16)%nat) by lia.
 rewrite R in V.
 assert (E:B (id f) (Nat.eqb n 0)).
 { apply (compute _ _ H _ _ _ _ _ _ F). unfold ev,not5,op,node,RV.resize,RV.cast.
   cbn [evalExpr]. unfold rd in V. rewrite V. do 16 (destruct n;[reflexivity|]);lia. }
 split; [exact E|].
 assert (D:rd d st (id m)=value 4 ((Z.of_nat n-1) mod 16)).
 { apply (compute _ _ H _ _ _ _ _ _ M). unfold ev,op,node,RV.resize,RV.cast.
   cbn [evalExpr]. unfold rd in V. rewrite V. do 16 (destruct n;[reflexivity|]);lia. }
 assert (Y:rd d st (id s)=value 4 (Z.of_nat (Nat.pred n))).
 { apply (compute _ _ H _ _ _ _ _ _ S). unfold ev,op,node,RV.resize,RV.cast.
   cbn [evalExpr]. unfold rd in D. unfold PhysicalGuard.read in E. rewrite E,D.
   do 16 (destruct n;[reflexivity|]);lia. }
 apply (compute _ _ H _ _ _ _ _ _ T). unfold ev,op,node,RV.resize,RV.cast.
 cbn [evalExpr]. unfold rd in Y. unfold PhysicalGuard.read in G. rewrite G,Y.
 destruct z; [reflexivity|]. do 16 (destruct n;[reflexivity|]);lia.
Qed.
Lemma capture_reset after r l w m a x :
 DutEdge.updates d st after -> rd d st 2 = value 1 (Z.b2z r) ->
 saves l w m -> drives m w (keep w (op a)) -> 0<w -> 0<=x<2^w ->
 rd d st (id a) = value w x ->
 word after (id l) = if r then x else 0.
Proof.
 intros U R L M W X V.
 pose proof (masked_value d st H _ _ _ _ _ M W X R V) as K.
 pose proof (width_of _ _ _ M) as T.
 rewrite (proj1 (typed _ _ H _ _ _ _ T)) in K.
 unfold word. rewrite (EdgeRetire.capture _ _ _ _ _ _ _ _ _ _ H U L T W),K. reflexivity.
Qed.
Theorem control c after r u pay data :
 checks c -> DutEdge.updates d st after -> rd d st 2 = value 1 (Z.b2z r) ->
 let s := state st c pay data in let i := drive st c r u in
 flag st (id (done c)) = DC.complete s i /\
 flag st (id (accept c)) = DC.accept s i /\
 flag st (id (run c)) = DC.advance s i /\
 flag after (id (busy c)) = (r && DC.busy_d s i) /\
 Z.to_nat (word after (id (cnt c))) = (if r then DC.cnt_d s i else 0%nat).
Proof.
 intros (W & C & K & E & T & A & S & F & D & I & X & P & Y & R & J & M & L &
         N & Q & G & V & Z0 & SC & SB) U Reset s i.
 pose proof (ArbKill.invert d st H _ _ _ _ _ A (tap_bit _ _ H _ _ _ K)) as a.
 pose proof (logical d st H _ _ _ _ _ S (tap_bit _ _ H _ _ _ W) a) as b.
 assert (surv:B (id (survive c)) (DC.live s i)).
 { unfold DC.live,s,state,i,drive. cbn [DC.busy DC.cancel].
   destruct (flag st (id (busy c))); exact b. }
 pose proof (ArbKill.invert d st H _ _ _ _ _ I surv) as j.
 assert (ac:B (id (accept c)) (DC.accept s i))
   by exact (logical d st H _ _ _ _ _ X (tap_bit _ _ H _ _ _ E) j).
 destruct (countdown _ _ _ _ _ _ _ C F N Q G ac) as [f g].
 assert (dn:B (id (done c)) (DC.complete s i)) by exact (logical d st H _ _ _ _ _ D surv f).
 pose proof (ArbKill.invert d st H _ _ _ _ _ Y f) as y.
 assert (ru:B (id (run c)) (DC.advance s i)) by exact (logical d st H _ _ _ _ _ R surv y).
 split;[exact (ReadRoute.bit_value _ _ _ _ dn)|].
 split;[exact (ReadRoute.bit_value _ _ _ _ ac)|].
 split;[exact (ReadRoute.bit_value _ _ _ _ ru)|].
 destruct (good_tap _ _ H 1 _ ltac:(lia) T) as [O e].
 assert (w:ev d st (tap_expr 1 (t (winner c) 2 0)) = value 1 (Z.b2z (DC.consume i))).
 { rewrite e. unfold i,drive. cbn [DC.consume]. change (0<=pick st 1 (t (winner c) 2 0)<2) in O.
   assert (pick st 1 (t (winner c) 2 0)=0 \/ pick st 1 (t (winner c) 2 0)=1) as [->| ->] by lia;reflexivity. }
 pose proof (logical d st H _ _ _ _ _ P w dn) as p.
 pose proof (ArbKill.invert d st H _ _ _ _ _ J p) as j'.
 pose proof (logical d st H _ _ _ _ _ M surv j') as m.
 assert (z:B (id (busy_d c)) (DC.busy_d s i)) by exact (disj _ _ _ _ _ L ac m).
 split.
 - unfold flag. rewrite (capture_reset after r _ _ _ _ (Z.b2z (DC.busy_d s i)) U Reset SB Z0
     ltac:(lia) ltac:(destruct (DC.busy_d s i);cbn;lia) z).
   destruct r,(DC.busy_d s i);reflexivity.
 - change (rd d st (id (cnt_d c))=value 4 (Z.of_nat (DC.cnt_d s i))) in g.
   assert (Hn:0<=Z.of_nat (DC.cnt_d s i)<2^4).
   { pose proof (proj1 (PhysicalPc.get _ _ H _ _ _ _ C)) as Bnd.
     unfold DC.cnt_d. destruct (DC.accept s i);[lia|]. unfold s,state. cbn [DC.cnt]. lia. }
   rewrite (capture_reset after r _ _ _ _ _ U Reset SC V ltac:(lia) Hn g).
   destruct r;[apply Nat2Z.id|reflexivity].
Qed.
End Gates.
End ExDiv.
