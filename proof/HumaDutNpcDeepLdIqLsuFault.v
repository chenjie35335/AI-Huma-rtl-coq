From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import LoadLogic ReadZero.

From Huma Require Import HumaNative HumaDutBus HumaDutStq HumaDutStqUpdate HumaDutStqWrite
 HumaDutPack HumaDutEdge HumaDutLdOwnerRead HumaDutLdOwnerPins HumaDutLdOwnerUpdate
 HumaDutExLoadAgPins HumaDutExLoadArray.
Import ReadZero Bus Stq StqUpdate StqWrite Pack LoadLogic LdOwnerRead LdOwnerPins LdOwnerUpdate
 ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdEval HumaDutResultCheck HumaDutNpcBankCheck HumaDutGuard.
From Huma Require Import HumaDutStore.
Import NativeStore.
From Huma Require Import HumaDutNpcDeepLdIqLsuMark HumaDutPc.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuFaultBit HumaDutExLoadResponse.
Module NpcDeepLdIqLsuFault.
Import ReadZero NpcBankCheck NpcDeepLdEval NpcDeepLdIqLsuMark NpcDeepLdIqLsuDataPins.
Definition out q:=let k:=misc (ExLoadAgPins.route q) in L (Stq.id k) (Stq.pg k) (Stq.ix k).
Definition sense q:=slice (pin (port q 16%nat)) 35 33 1.
Definition failed st q:=flag st (ff q 10).
Definition incoming st q:=grab st (pin (port q 16%nat)) 33 1.
Definition pages:=[796;797;855;856]%nat.
Definition mask:=Eval vm_compute in map (fun n=>existsb (Nat.eqb n) pages) (seq 0 857).
Definition pins:list (list Z):=[[6613142396929;6013192360325];
[6609954723911;6005709721985];
[6606918047634;5998881395071];
[6603562604234;5991667192189];
[6600391710221;5984603984251];
[6596734276915;5977037459833];
[6593345279081;5969571598711];
[6590107276200;5962005074293];
[6586735055583;5954371441011];
[6583748710957;5946838471025];
[6580678480246;5939674599791];
[6577490809016;5932493951341];
[6574487687173;5925598515561];
[6571182573635;5918384312679];
[6568112342924;5911505654117];
[6564505241269;5903855243619];
[6561082689001;5896339050849];
[6557827908903;5888873189727];
[6554455688286;5881088561501];
[6551519675311;5873639477595];
[6548482999034;5866106507609];
[6545395991106;5858774864215];
[6542342537612;5851912982867];
[6538987094212;5844916883793];
[6535983972369;5838222774607];
[6532443977794;5830740136269];
[6528954316658;5823106502987];
[6525749868211;5815657419081];
[6522411202028;5807939899719];
[6519408080185;5800423706949];
[6516438512776;5792706187587];
[6513435390933;5785508761921];
[6510281274137;5778529440061];
[6506858721869;5771248128315];
[6503805268375;5764537241913];
[6500214943937;5757138489655];
[6496708503652;5749873955125];
[6493369837469;5742659752243];
[6489997616852;5735042896177];
[6486977717792;5727543480623];
[6478337451037;5711621902637];
[6434364363406;5623507964203];
[6405826315461;5546987082019];
[6374335477306;5451457614111];
[6347391264996;5358629277981];
[6318668669492;5263485686043];
[6289744745577;5167184466201];
[6262330771191;5075949965591];
[6235084570783;4985252335893];
[6225571886957;4895829774611];
[6204885578396;4804461056273];
[6167002620613;4725037715727];
[6158026809518;4678447386891];
[6138682676490;4588152410377];
[6620423709107;6027352330503];
[6586718278366;5954103005571];
[6554388579418;5879779938667];
[6522209875424;5805842747733];
[6489511077559;5732106883391];
[6229682305122;4963693613353];
[6451007362670;5639479873805];
[6432267211281;5619582095655];
[6429213757787;5611965239589];
[6423459172356;5596597309729]].
Definition path q n:=cell (nth n (nth (Z.to_nat q) pins []) 0).
Definition test_with (g:ReadZero.link->bool) f n:=let q:=Z.of_nat n in
 (g (path q 0%nat) && drive f (out q) 1 (VExprCond (ref (LdOwnerPins.alloc (LdOwnerPins.route q))) (op (path q 0%nat)) (op (path q 1%nat))) && drive f (path q 1%nat) 1 (VExprCond (sense q) (RV.lit 1 1) (op (regAt q 10)))) &&
 widthb f (port q 16%nat) 35 && widthb f (regAt q 10) 1.
Definition test:= Eval cbv beta delta [test_with] in (test_with inputb).
Local Lemma computed: let c:=ResultCheck.decode NpcDeepLdIqLsuDataPins.input_mask inputs in
 forallb (test_with (byinput c) (ResultCheck.cache mask)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma valid:forallb (test (ResultCheck.cache mask)) (seq 0 64)=true.
Proof.
 apply forallb_forall. intros n H.
 pose proof (proj1 (forallb_forall _ _) computed n H) as X.
 unfold test_with in X. rewrite byinput_ok in X. exact X.
Qed.
Local Opaque port.
Lemma signal d st q:observed d st -> 0<=q<64 ->
 ev d st (sense q) = NativeStore.value 1 (Z.b2z (incoming st q =? 1)).
Proof.
 intros H Q. pose proof (proj1 (forallb_forall _ _) valid (Z.to_nat q) ltac:(apply in_seq;lia)) as C.
 unfold test in C. rewrite Z2Nat.id in C by lia. cbv zeta in C. rewrite !andb_true_iff in C.
 destruct C as [[_ B] _].
 destruct (fragment d st H (pin (port q 16%nat)) 35 33 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
   (width_ok _ _ _ B)) as [J E].
 fold (incoming st q) in J,E. unfold sense. rewrite E.
 assert (incoming st q=0 \/ incoming st q=1) as [-> | ->] by lia;reflexivity.
Qed.
Lemma step init env s p q:
 DutTrace.legal init env s (S p) -> 0<=q<64 -> allocated (fst(s p)) q=false ->
 failed (fst(s(S p))) q=false -> failed (fst(s p)) q=false /\
 (incoming (fst(s p)) q =?1)=false.
Proof.
 intros L Q A F. set (st:=fst(s p)) in *.
 pose proof (proj1 (forallb_forall _ _) valid (Z.to_nat q) ltac:(apply in_seq;lia)) as C.
 unfold test in C. rewrite Z2Nat.id in C by lia. cbv zeta in C. rewrite !andb_true_iff in C.
 destruct C as [[[[I U] D] B] W]. apply drive_ok in D. apply drive_ok in U.
 destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (d&H&R).
 pose proof (signal d st q H Q) as G.
 assert (Y:word st (id (path q 1%nat))=if incoming st q=?1 then 1 else word st (ff q 10)).
 { refine (ExLoadResponse.conditional d st H (path q 1%nat) 1 _ _ _ (incoming st q =? 1) 1 (word st (ff q 10)) ltac:(lia) D G _ _).
   - split;[lia|reflexivity].
   - exact (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ W)). }
 assert (Clean:word st (id (out q))=word st (id (path q 1%nat))).
 { destruct (R _ _ _ (input_ok _ I)) as [v V].
   pose proof (StqWrite.flagbit d st H _ (proj1 (LdOwnerPins.valid _ Q))) as F0.
   change (PhysicalGuard.read d st (Stq.id (LdOwnerPins.alloc (LdOwnerPins.route q))) (allocated st q)) in F0.
   rewrite A in F0.
   destruct (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D)) as [X E].
   apply (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ U)).
   apply (compute _ _ H _ _ _ _ _ _ U). apply resize_same;[lia|exact X|].
   unfold ref,op,node,ev,PhysicalGuard.read,rd in *. cbn [evalExpr]. unfold rd in *. subst st. rewrite F0,E,V. reflexivity. }
 unfold failed,flag in F. change ((NpcDeepLdIqLsuFaultBit.value (fst(s(S p))) q=?1)=false) in F.
 rewrite (NpcDeepLdIqLsuFaultBit.on_trace _ _ _ _ _ L Q) in F. fold st in F. rewrite A in F.
 change ((word st (id (out q))=?1)=false) in F. rewrite Clean,Y in F.
 destruct (incoming st q=?1);[discriminate|]. exact (conj F eq_refl).
Qed.
End NpcDeepLdIqLsuFault.
