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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
From Huma Require Import HumaDutLdTrace HumaDutCommit HumaDutCsrEvent HumaDutLoadHistory
  HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadAddress HumaDutNpcFetch.
Import LoadLogic.
From Huma Require Import HumaDutReadTree HumaDutReadRoute HumaDutReadZero.
From Huma Require Import HumaDutPc. Import PhysicalPc.
From Huma Require Import HumaDutLdClass HumaDutResultRd.
From Huma Require Import HumaDutRobWrite HumaDutRobMask HumaDutWritePath HumaDutChecker
 HumaDutFetchLine HumaDutRobFlags HumaDutResultPath.
From Huma Require Import HumaDutSlotsBank0 HumaDutCapture0.
From Huma Require Import HumaDutNoWrite HumaDutResult HumaDutResultCommon HumaDutResultGraph
  HumaDutLdStep HumaDutWbBase HumaDutPrf.
Import NoWrite.
From Huma Require Import HumaDutRdDecode HumaDutRdPlan HumaDutRdLookup HumaDutRdStep.
From Huma Require Import HumaDutUpper HumaDutUChain.
Import Upper.
From Huma Require Import HumaDutUData HumaDutSeqDecode HumaDutStatusBits.
From Huma Require Import HumaDutNpcNextField.
Import NpcNextField.
From Huma Require Import HumaDutUMux.
From Huma Require Import HumaDutNpcNextIndirect HumaDutUValue.
From Huma Require Import HumaDutBankRef HumaDutCsrNormalImmediate HumaDutStqWrite HumaDutCsrWrite.
Import NpcNextIndirect.
Local Open Scope Z_scope.

From Huma Require Import HumaDutCsrPathTable HumaDutCsrNormalSkip HumaDutIrqPack HumaDutIrqBits HumaDutTrapLogic.

From Huma Require Import HumaDutRobDoneGrant HumaDutRobDoneLanes HumaDutRobDone HumaDutFenceNextSlot HumaDutNpcRob HumaDutRobDoneSpan HumaDutGrant HumaDutCsrNormalBuffer HumaDutCsrPathRoute.
From Huma Require Import HumaDutWbRobMask.
Module CsrPathHead.
Import Result RobFlags RobPermit.
Fixpoint path i t (steps:list (pin*pin)) z :=
 match steps with
 | [] => drives z 1 (VExprBinOp VBinBOr (node t) (RobFlags.field i 5))
 | (p,r)::xs => located (pg r) (ix r) (id r) 1 /\
    drives p 1 (VExprBinOp VBinBOr (node t) (node (id r))) /\ path i (id p) xs z
 end.

Record chain:=Chain {number:nat; first:pin; gates:list (pin*pin); last:pin}.
Definition rows:=[
 Chain 0 (P 58192 218 275)
    [((P 58193 222 260),(P 58205 218 280));
     ((P 58195 247 150),(P 58194 218 276));
     ((P 58197 250 228),(P 58196 218 277));
     ((P 58198 251 76),(P 58213 218 283));
     ((P 58199 266 39),(P 58211 218 282));
     ((P 58201 267 623),(P 58200 218 278));
     ((P 58208 268 54),(P 58206 250 227))] (P 58209 268 458);
 Chain 1 (P 58223 218 688)
    [((P 58225 225 11),(P 58237 218 693));
     ((P 58227 247 180),(P 58226 218 689));
     ((P 58229 250 254),(P 58228 218 690));
     ((P 58230 251 115),(P 58244 218 696));
     ((P 58231 266 62),(P 58242 218 695));
     ((P 58233 267 639),(P 58232 218 691));
     ((P 58239 268 69),(P 58238 250 253))] (P 58240 268 467);
 Chain 2 (P 58256 219 72)
    [((P 58257 228 11),(P 58270 219 77));
     ((P 58259 247 203),(P 58258 219 73));
     ((P 58261 250 271),(P 58260 219 74));
     ((P 58262 251 144),(P 58277 219 80));
     ((P 58263 266 75),(P 58275 219 79));
     ((P 58265 267 647),(P 58264 219 75));
     ((P 58272 268 76),(P 58271 250 270))] (P 58273 268 471);
 Chain 3 (P 58288 219 477)
    [((P 58289 231 11),(P 58301 219 482));
     ((P 58291 247 226),(P 58290 219 478));
     ((P 58293 250 288),(P 58292 219 479));
     ((P 58294 251 173),(P 58308 219 485));
     ((P 58295 266 88),(P 58306 219 484));
     ((P 58297 267 655),(P 58296 219 480));
     ((P 58303 268 83),(P 58302 250 287))] (P 58304 268 475);
 Chain 4 (P 58319 219 884)
    [((P 58320 234 11),(P 58333 219 889));
     ((P 58322 247 249),(P 58321 219 885));
     ((P 58324 250 305),(P 58323 219 886));
     ((P 58325 251 202),(P 58340 219 892));
     ((P 58327 266 101),(P 58338 219 891));
     ((P 58329 267 663),(P 58328 219 887));
     ((P 58335 268 90),(P 58334 250 304))] (P 58336 268 479);
 Chain 5 (P 58351 220 307)
    [((P 58352 237 11),(P 58364 220 312));
     ((P 58354 247 272),(P 58353 220 308));
     ((P 58356 250 322),(P 58355 220 309));
     ((P 58357 251 231),(P 58372 220 315));
     ((P 58358 266 114),(P 58370 220 314));
     ((P 58360 267 671),(P 58359 220 310));
     ((P 58366 268 97),(P 58365 250 321))] (P 58367 268 483);
 Chain 6 (P 58382 220 718)
    [((P 58383 240 11),(P 58396 220 723));
     ((P 58385 247 295),(P 58384 220 719));
     ((P 58388 250 339),(P 58386 220 720));
     ((P 58389 251 260),(P 58403 220 726));
     ((P 58390 266 127),(P 58401 220 725));
     ((P 58392 267 679),(P 58391 220 721));
     ((P 58398 268 104),(P 58397 250 338))] (P 58399 268 487);
 Chain 7 (P 58414 221 155)
    [((P 58415 243 11),(P 58427 221 160));
     ((P 58417 247 318),(P 58416 221 156));
     ((P 58419 250 356),(P 58418 221 157));
     ((P 58420 251 289),(P 58435 221 163));
     ((P 58421 266 140),(P 58433 221 162));
     ((P 58423 267 687),(P 58422 221 158));
     ((P 58429 268 111),(P 58428 250 355))] (P 58431 268 491);
 Chain 0 (P 89882 218 292)
    [((P 89869 222 267),(P 89893 218 296));
     ((P 89870 247 157),(P 89880 218 290));
     ((P 89871 250 236),(P 89881 218 291));
     ((P 89872 251 84),(P 89883 218 293));
     ((P 89873 266 47),(P 89884 218 294));
     ((P 89874 267 630),(P 89877 218 289));
     ((P 89875 268 60),(P 89894 250 235))] (P 89876 268 463)].
Definition pages:list nat:=[218;219;220;221;222;225;228;231;234;237;240;243;247;250;251;266;267;268]%nat.
Definition wired (f:WbRobMask.lookup_fn) r v:=f (pg r) (ix r)=Some (assignment (id r) 1 v).
Definition typed_bit (f:WbRobMask.lookup_fn) r:=
 match f (pg r) (ix r) with Some (RV.Eqn k w _ None _)=>k=id r /\ w=1|_=>False end.
Fixpoint cached f i t (steps:list (pin*pin)) z:=
 match steps with
 | [] => wired f z (VExprBinOp VBinBOr (node t) (RobFlags.field i 5))
 | (p,r)::xs => typed_bit f r /\
    wired f p (VExprBinOp VBinBOr (node t) (node (id r))) /\ cached f i (id p) xs z
 end.
Definition certificate f r :=
 wired f (first r) (test (tap_expr 5 (row (number r) 0)) (RV.lit 5 7)) /\
 cached f (number r) (id (first r)) (gates r) (last r).
Fixpoint table f rs:=match rs with []=>True | r::ts=>certificate f r /\ table f ts end.
Lemma checked : let f:=WbRobMask.cache pages in table f rows.
Proof. vm_compute;repeat constructor. Qed.
Lemma restore i t steps z : cached (WbRobMask.cache pages) i t steps z -> path i t steps z.
Proof.
 revert t. induction steps as [|[p r] xs IH];intros t X.
 - unfold cached,wired in X. rewrite WbRobMask.cache_ok in X. exact X.
 - destruct X as (T&A&D). unfold typed_bit in T. unfold wired in A.
   rewrite WbRobMask.cache_ok in A,T. exact (conj T (conj A (IH _ D))).
Qed.
Definition line j:=nth j rows (Chain O (P 0 0 0) [] (P 0 0 0)).

Lemma lookup f rs: table f rs -> forall j,(j<List.length rs)%nat ->
 certificate f (nth j rs (Chain O (P 0 0 0) [] (P 0 0 0))).
Proof.
 induction rs as [|r rs IH];[intros _ j X;cbn in X;lia|].
 intros [A B] [|j] X;[exact A|]. exact (IH B j (proj2 (Nat.succ_lt_mono _ _) X)).
Qed.
Lemma member j : (j<9)%nat -> certificate (WbRobMask.cache pages) (line j).
Proof. exact (lookup _ _ checked j). Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma propagate i steps z : (i<8)%nat -> forall t, path i t steps z -> B t true -> B (id z) true.
Proof.
 intro I. induction steps as [|[p r] xs IH];intros t T X.
 - exact (RobFlags.either d st H z _ _ true _ T X (RobFlags.field_at _ _ H i 5 I ltac:(lia))).
 - destruct T as [R [G U]]. apply (IH _ U).
   exact (gate_or d st H _ _ _ _ _ _ _ G X (tap_bit d st H _ _ _ R)).
Qed.
Lemma marker i a steps z : (i<8)%nat -> proper 5 (row i 0) ->
 drives a 1 (test (tap_expr 5 (row i 0)) (RV.lit 5 7)) ->
 path i (id a) steps z -> kind st i=7 -> B (id z) true.
Proof.
 intros I P T D K. apply (propagate i steps z I _ D).
 pose proof (FenceSlot.kind_eq d st H i _ _ _ 7 P T ltac:(lia)) as X. rewrite K in X. exact X.
Qed.
Lemma row_mark j : (j<9)%nat ->
 kind st (number (line j))=7 -> B (id (last (line j))) true.
Proof.
 intro J. destruct (member j J) as [T U]. unfold wired in T. rewrite WbRobMask.cache_ok in T.
 refine (marker _ _ _ _ _ _ T (restore _ _ _ _ U)).
 - do 9 (destruct j;[vm_compute;lia|]);lia.
 - do 9 (destruct j;[vm_compute;repeat constructor;discriminate|]);lia.
Qed.
Lemma mark i : (i<8)%nat -> kind st i=7 -> flag st (flush (names i))=true.
Proof.
 intros I K. apply (ReadRoute.bit_value d st).
 pose proof (row_mark i ltac:(lia)) as T.
 do 8 (destruct i;[exact (T K)|]);lia.
Qed.
Lemma force : kind st 0=7 -> RobDone.single st=true -> flag st 89879=true.
Proof.
 intros K V.
 assert (Y:B 89876 true) by exact (row_mark 8 ltac:(lia) K).
 pose proof (proj1 (CsrIrq.actual _ _ H)) as G.
 assert (Q:B 58454 true).
 { pose proof (tap_bit _ _ H 58454 286 41 ltac:(vm_compute;auto)) as Sel.
   destruct (flag st 58454);[exact Sel|].
   pose proof (LoadLogic.mux d st H 58583 296 549 8 58454 (RV.lit 8 1) (node 58582) false 1 _
     ltac:(vm_compute;reflexivity) ltac:(lia) Sel ltac:(split;[lia|reflexivity])
     (PhysicalPc.get _ _ H 58582 8 295 230 ltac:(vm_compute;auto))) as M.
   assert (W:word st 58583=word st 58582).
   { unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ (proj2 M)). reflexivity. }
   unfold RobDone.single in V. rewrite (RobGrant.single_mask _ _ H),V in W.
   assert (Bit:Z.testbit (word st 58582) (Z.of_nat O)=true) by (rewrite <- W;reflexivity).
   pose proof (proj2 (proj1 (proj1 (proj2 (RobDone.prefix_bit _ _ H O ltac:(lia) Bit) O (Nat.le_refl O))))) as Bad.
   rewrite (mark O ltac:(lia) K) in Bad. discriminate. }
 pose proof (CsrIrq.lor d st H 89878 269 585 89876 58447 _ _ ltac:(vm_compute;reflexivity) Y G) as X.
 exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.land d st H 89879 287 110 58454 89878 _ _ ltac:(vm_compute;reflexivity) Q X)).
Qed.
End Run.
Theorem event start env s j i :
 DutTrace.legal start env s (S j) -> (i<8)%nat ->
 let old:=fst (s j) in Priority.event (env j) (env (S j)) old i ->
 kind old i=7 -> i=O /\ flag old 89879=true /\ RobSpan.count old=1%nat.
Proof.
 intros L I old E K.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (RobDone.event _ _ _ _ _ L E) as [_ [_ [A [_ [P F]]]]]. fold old in A,P,F.
 assert (V:RobDone.single old=true).
 { destruct (RobDone.single old) eqn:S;[reflexivity|].
   pose proof (proj2 (proj1 (proj1 (proj2 (P eq_refl) i (Nat.le_refl i))))) as M.
   rewrite (mark d old H i I K) in M. discriminate. }
 assert (X:i=O).
 { unfold RobDone.single in V. apply orb_true_iff in V as [T|T];[exact (A T)|exact (proj1 (F T))]. }
 subst i. pose proof (force d old H K V) as G. split;[reflexivity|]. split;[exact G|].
 fold old in H. unfold RobSpan.count. unfold flag in G. apply Z.eqb_eq in G.
 rewrite (NpcRob.flush_mask _ _ H ltac:(lia)). reflexivity.
Qed.
Theorem grant start env s j i :
 DutTrace.legal start env s (S j) -> (i<8)%nat ->
 let old:=fst (s j) in Priority.event (env j) (env (S j)) old i ->
 CsrPathRoute.grant old i=(kind old i=?7) && negb (LdEnable.trap old) && CsrNormalBuffer.valid old.
Proof.
 intros L I old E. unfold CsrPathRoute.grant,Grant.access.
 destruct (kind old i=?7) eqn:K.
 - apply Z.eqb_eq in K. destruct (event _ _ _ _ _ L I E K) as [-> [G N]]. fold old in G,N.
   now rewrite N,G,K.
 - destruct (flag old 89879) eqn:W;[|now rewrite !andb_false_r].
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
   fold old in H. unfold flag in W. apply Z.eqb_eq in W.
   unfold RobSpan.count. rewrite (NpcRob.flush_mask _ _ H ltac:(lia)).
   destruct i;[rewrite K;reflexivity|reflexivity].
Qed.
End CsrPathHead.
