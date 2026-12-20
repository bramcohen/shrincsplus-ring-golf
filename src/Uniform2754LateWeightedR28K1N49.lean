import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N49

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,49,28⟩
def factors := Factors.ofNum 4932 8418 5500

private def p28 : Recipe := ⟨0,65537,0xd14a79befa7221800d108616595281ac00d34a79befa7221800d308616595281ac00d54a79befa7221800d508616595281ac00d74a79befa7221800d708616595281ac00d94a79befa7221800d908616595281ac00db4a79befa7221800d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨239,65538,0xd78f6604587cb8600d7909163a2d67cf00d7915602214608400d7c8379f1e52a2e00d7d190439b0a00900d7d6e38f24c24ca00d7314848bf4167500d77cad43378520200d7a598e3f06c7ba00db02cb76b2376bb00d5f3c301bbb4c1d00db4e1eb70fa8e2800d74194280959c3200dba69e1a0eea49e00d791dbf6aefd09b00dd01a5fd39cf5b900d7da44a84629feb00dd1e73b80114b3100d7bea40fd20687a00dbb2844a493722000d1616e6ed2b3f8600d78faa0eec2694300d790d56e368058d00d7919a0cb4efe4100d7c88bfffcf883300d7d1e4a479afe0e00d7d737f003682d100d731aa328a181c100d77d0f2d025bd4e00d7a5facdbb4330600d9228eb7a858d4500d5f41385fc52d0900d9776484e56cec900d741c9104b945dd00d9db3426480ee4900d792200142a6e5800db21db79785ca1200d7da990924cfdf100db40703c0468c7300d7bf05f99cdd3c600d9c3a94fbbb5e4300d164832d89c1a96⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨349,65538,0xd79f4f817c79ae100d7a1bb2a5d85c480000000000000000000d7490a7f36f4f3600d753be5339c6c2c0000000000000000000d37a6dd099440dd00d50fa83dc8f8fc200dbd955092ed949000d7ad686f0d1a69700dbea8c1a611f65400d7b8d912be707d500dbe317e0f5e078800d7a36296c28bf3700dbb2258efe874f100d75a9ed7f2bd50200db31ccd3938bcc400d54a9f59f4a8efe00d5ab64aa30d7d9a00cdc8a0d2c9879ef0000000000000000000d79f92481aa541700d7a1fe55af1aa080000000000000000000d748b1fe07c781c00d7536782fabb6b80000000000000000000d37359a2129122200d50c2d3addf37d200db0d421aa69a22d00d7adee99ace480800db1796cacc02d4f00d7b9532db9439a100db13e8e06f1906600d7a3a606af77e9500d9f15d60b78b2db00d75a491a6dcaed000d95e01458515d2c00d5472d9199d707d00d3d34b1480268c500cd4fec71ca49ecd⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨244,71311,0xd5f85bf749d8758000000000000000000000000000000000000d5386121b260379000000000000000000000000000000000000d13db715ffb095700dbacd6f1f317be000d77390b3f7675d100db7f2ad6a84171300d7464160e2780dc00db3c418f9c14fe100d5fc1c91777155800d9cb3768a891cae00d544974da11382200d7ec2c07a48c09100d1be66e8f523bd500d30ca91b7d619c100c981c8d9ccd5652000000000000000000000000000000000000d5f5575c88fb199000000000000000000000000000000000000d533315b70a5e58000000000000000000000000000000000000d121bca36e71b4b00d9ec62797609cdd00d77360415400c8f00d9b96c2925aa17500d7458a29900926700d96d73c501c0aad00d5f91891604f44600d90a7c2102c807c00d53f65e2768a88e00d71dfd7f5a3f89400d1a1d2ab86db30900d129b7ab0d686d700c9360bda09cc23d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨355,78406,0xd92463190ca5e5900d5a3b6b8396fd5900d7db7917d969c7000d54a57bf2e8055100d75e7d804bdc82600d3bd6e71bb41e3800d5be4ebd130d00000d1d7ddf4593c79700d3901eadd424a5800cdc2c2fc77b814b00cd22b3a597dae4c00c52b575b8933685⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨441,83781,0xd138d85c9d8d8a900d140b9e7ddf3a3c00d145e6f88c52fc400cde9e7134c28f4800cf1650541352b5000cf2952c1241ee7e00c739176d146822e00c997f20935f56da00cb11bdaf7fbe14d00d7c75f794aa62c500d3735cdbf600db700d755aa03ad6ef3700d30eb04c146f6a400d5c7ca4248c7c4300d1496dba99e293b00d3fd5402975e62f00cf3562d05cf893d00d17a0644a7b46ea00cb3c70900f3f69b00c9948216f98314e00c146031949d4d2500d138fc34bcd86ca00d140ddbffd3e85d00d1460ad0ab9dde500cdea34b44929c5400cf16772491d31d400cf297991a29f50400c73a4c4b2e8649300c9985c163a5838500cb11f2b601ef7a200d7085d0dda1b6a800d373813a4d37d3100d58ebdfbed6f3de00d30ecb562a49dd300d50b15b539ba03e00d1499192b92d75b00d32cb896f47d87a00cf3589a0db78fc300cfc42abd31ac33000cb3ca5969170cf100c7ca2d436ea004000c146cad892cd7e2⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨468,87516,0xcdafd552729583b00cdba1307a9559b80000000000000000000cb50e256c4152fb00cb7ac6fb47db9370000000000000000000c5025755cfd146000c70dbf4255a957200d55c7785dbac70f00d11759bdfde891200d3f45b04a000e3e00cf84fc28002909c00d33e6f040b7bf9500cdc12ef871911bb00d1570d52f0abac600cb9695768b6c97f00cdfeded7bb9539c00c782ea68d78c2d500c5e4ea7f7bf9f2e00bd89e8830ef53da0000000000000000000cdaff69cdecc00400cdba352648046850000000000000000000cb50a915fb70bff00cb7a90d71c457340000000000000000000c3f881e60ca247300c70c5e76173e52e00d395d7482a057d600d1178b08c5a165600d324ed6d9f966e700cf8535d1367ee0200d176397c39ed23b00cdc151a7a1c8dc500cf95a8e921034f100cb96614be0713c800cd307ba3259c48d00c781939b83c4fb700c521f0ef37960e400bd6460bc98046f6⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨543,89598,0xcb21fcfd57c6616000000000000000000000000000000000000c7cf4651ee20e12000000000000000000000000000000000000c1b3d57782a504200d1e8182ef6e26a300cd83a30becadc8500d15656ee727bd7500cd07748c476d62d00cfa8aa56d26f75900cb276c8ffb226a600cdbca6ffe55c8fb00c7fe7d7e7e24e2c00cb3bf920f5560a200c390e03eb20c58900c31f81d70e1c70600b9979203128b802000000000000000000000000000000000000cb21b45b11f0a71000000000000000000000000000000000000c7cd87bf800a6f5000000000000000000000000000000000000c1a483b80d6023000d11cb2843e73b6b00cd83d0948b67f1200cf91870b0195c0600cd0775711db44ef00cdf3de162ab3cd400cb27245afd6e42300cd074cc35d2f77200c7fcbe3e59dd50f00c9793b14aa102f500c38a8593e87dae300c152a38f2657d3400b969c25c3c3c1f7⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨533,91145,0xcd7aab567af00e000c9ff0ed05cdca7900cd061822aa0123000c953a4de785dbf300cb3d8af73ff158600c76e86cc46e102300c93fe41af794d9200c522cd0c7c7332e00c5a13e80b71812000bf50cc7f05570aa00bd74364df3a3eee00b544db9031d810b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨435,93042,0xc38dbbb4ba2413e00c39ab4020d3a7a500c3a338affb84d2300bfe87f56c7e768e00c11d5ea97a9239100c134cccc7b2911360b905fbcc9038ea800bb38f5569604aa400bba13780dbfb6cc00cb9841f18f9dac200c73f4175ed80fab00cb11cca3b654f3100c59c36787bbc5c300c93d6e1881cb1a200c3a9065ea58ce7100c72a0dcb1b9e1a200c143ab005124cde00c353d644d42572a00bbe1061b46b7db000bb179cf9737fee000b1bae9efb51d75b00c396a6c88c3721500c3a39f15df4d87c00c3ac23c3cd97dfa00bff8531cb7c581d00c125488c728145900c13cb6af73181da60b93190bcc23caa500bb47dce300802d500bbb01f0d4676efb00cdde3a3ed61ad2000c745307c58fcc9d00cd40b9964534c2400c5a405bcd30c39900cb73d556f509c9400c3b1f172779ff4700c95d22e84af9d2e00c14b94e34913da400c58e149de0015db00bbefeda7b1335e000bd478900b42b7b100b1e44e48d4278c3⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨788,94558,0xbfcee363eb56f1f00bfdd089f1c71ee60000000000000000000bd2a7f784d11cef00bd5982a3686dd7e0000000000000000000b5a54bedcc7de6500b7a600961f3dd2f00c7e4786e31a15a100c3785498e292abf00c73ff691eecab2a00c1de73bae6a978700c56e4fd3b2141c900bfe6e359319b71200c35aad098f92e2300bd78d98620a0d4400bfb19bafa16552a00b92b50a81d56c7700b76a6b55bfe0dfd00af0fbed097ecce20000000000000000000bfe57e709fbf81e00bff3d877974a3a40000000000000000000bd3f67d4aec77d100bd6f0d6a5cc0a350000000000000000000b705f18899d729000b7d989aed92d87000cb1bc0490a3170b00c3872564ef56ef200c976ccf43197b0000c1f249f007d79f600c7ad17c21a394ee00bffdd729e17724200c5961771930e2ec00bd8ecb5d5a6798c00c1fbec3e5b2e90300b9467cd66913a9a00b9a8887b12238a400af5c1fe19982189⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨877,94972,0xbd148cac598d951000000000000000000000000000000000000b985c37419c76b8000000000000000000000000000000000000b360198f3ba363f00c5193a5fc19814a00bfb41b7ab0cc08e00c372875a6c120ac00bf14e1c793cfe5400c1a91474ef01c4400bd1b01663860a9e00bf96b05d2ddb90a00b9b6b397989c7b000bd0468758e1567300b53b2329bf9b91f00b3b06e0da8fb7c800ab1fd6fd1053aa1000000000000000000000000000000000000bd2b212a6689951000000000000000000000000000000000000b9b18ec6b380970000000000000000000000000000000000000b3c9fb5b3c072f900c7496d40eae605200bfd05d434aa3a9100c5b2084d0b57a2400bf282a80968d23f00c3f1eed6797831a00bd31cdf716c50a400c1dc63d7261792300b9e403d04da47cb00bf3109dcb3cf52300b5750c7b134f24b00b5fa8aea405196700ab91f379515d197⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨999,95002,0xc37dd7c97b3e9a900bd154d01a2d2cbe00c1f6c352945ad4800bb62a65f06deb6c00c11f8a059b9da8e00b96e6445fef336d00bf0f667cb53955a00b71a69778d3d66a00bb4ad936393ce1d00b17b8bae1195ef500b30b89eb43bab0000a798ed108543d0a⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨546,109248,0xb74233122f2037a00b74d844316786c900b754f30de437d1e00b360b6062dc996e00b39a9c665d15b7900b3bb99fcc16221b60ab918ef54a65ce200adab6d2793ed45f00af1c72e218bcc4e00c11cb5538f4ce3500bb66027a717f29600bf45fab6b118b7a00b98a30674c4d11c00bd425ba3de64c7d00b75a0369f1dedf500bb065e3c924141b00b3d08941190072600b7116d8b221374100af47bd512da16b400adc76aae09540be00a51ac97c7e3cce9⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨277,107597,0xb372ec4f616c4ae00b37eb0f88edefbc0000000000000000000afb3e4ef76244eb00aff6cb7d385327d0000000000000000000a9297c9c472701700ab19aecb7fec98f00bd3642b60a525c100b78392a46ba469b00bb68cbd3ca00ba200b5b20ca56aee21400b96cc525c8016b300b386e5ff35276bb00b734d9ab2954c2300b111af4d71dc02000b361ee94d22114400ab91c7687e9041200ab14f9cc9c0c99300a14772cef7580ef⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨301,106478,0xafbd43b60775c46000000000000000000000000000000000000ad1d20557a8efe8000000000000000000000000000000000000a5d87416676145300b95f00a1709036e00b3b57c3407435e000b79d0939f663e4700b1f09fc3297109500b5a88968518fbc800afc7c87e9c930ba00b36e4a563f7fce300ad403ac653450b400afa9dbe2bd06b9d00a79e4235a7b037100a74324a991454b9009d5aed93b23e7d5⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨402,106087,0xb599ebcebe763f100affc08e20f1346400b3e39b68d6009de00af20ecf9829b6ef00b1f078a1d454b7900ad07bef7c80576b00afa539d06cb420500a960ab2afc1337800abccf98f1687df600a373e9181a1c49900a349286448115b200993b67c1284a966⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨292,107008,0xa914a51970fddd200a91dfa54594b27b00a9241b81ea7c32d00a52acda0e5cbb0700a55cac3ac12cf8a00a5791676ef62835609d2b26845723358009f58144fd97ed26009fcb34f610d998200b1e497f6a34bd3a00ad2859a3f16e10100b11a750ae5841da00ab4c2542931bd9500af1beb2e80cd1e900a9284893f420dce00abd01f15640aafa00a58b1e6eeeb169a00a7d66429de14c6800a108d53be252d70009f66f498f1c84740095aa476010c559d⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨259,107892,0xa5405e52e97c96b00a54a53856621ada0000000000000000000a16e9cfcbe16a4300a1a7d5ccea7db61000000000000000000099dd968e92ead8e009bcb23c97245be600af17e4f09dd688d00a952c53b4daaf8500ad442186e3793aa00a779997186131dd00ab458c57689347b00a55144490f1cf0900a90f8452e20242300a1cdf94a30f7c1d00a52df3ee818c185009d46f2e2c9bb143009bca4e14bb6a950009305c870477e03b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨276,107963,0xa17fe5e43b21f730000000000000000000000000000000000009ddf15398eeabf50000000000000000000000000000000000009784348c045b46100ab445222955b88900a585fe08e4e9a5b00a9780acf6b59da100a3b3f23b45e86a100a77c14c8d008c2a00a188e6aafca8ab100a5411d52bdfd39c009f0d68770a63ff000a16be977950d412009954ea5f517bbf40099135907bd1fc61008f1dda9c3b6f477⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,108035,0xa77cc33bd888b3300a1c6b55c38e413f00a5b8ef061003d38009ffb7c5f5de349f00a3bbe76a2490c81009dc604bb67886ec00a170edc638f61e8009b292562919b42a009d8bee480da6876009534ea32efeade300951ca6246c972160089e9def76b4368d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,108747,0x99e116486eaacb50099f077ca5ff4cf30099fabb7c321dfc00097054812bb35d5700972dcf0b2355bae009744b83a8827e9f008f06623b651bcc80091352d18a3f657b00918e59721ef7dd800a3bbe238ab664c9009f08557d32e487f00a1fd30cc3a27602009d2378a3c7510b0009ff83d8bc77f394009b00c3d03b674db009d96687d87b2fee0097531e365b7e3670099998f3d088f37f0091c6e838b802d8700911ea7c46eb89b40087616c3374dc52c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,109081,0x970dde53801715d00971639c1742849e0000000000000000000933120d72d40397009360abdc64a938000000000000000000008b2ff83988e819a008d6c0fd43d51dea009febe0027221b67009b24108dfa44e2b009f1947763907f5b009941770b665e122009d172d924e78b0900971bf7110a1ba770099cbe0c695bab5b00937fd8cb46c88bc0095f723c668a8458008f05d7f114f0ae9008bdf565ff509e5b007f05a626cddcb03⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,108877,0x932d27adda67aa00000000000000000000000000000000000008f6793418fd6efc00000000000000000000000000000000000087466415c73411c009d098f796328a2e00973b3c46eb40da1009b307a33292614500955c3178be2257900992f86b4817a3b200933482f0783209f0095f65b37f6a0af8008f98e027fa1887200930ea1ef823498b0089b530e43f6cc5600838f9ee9ebe2d4d00772b66ddeb466b2⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,109084,0x991e66cfc47f265009353aee3d151b4d009746d66ec3740c1009174aa2b25311d100954156b26197035008f4286e5bcd2b6d0091fe9cc4c1d5c21008b82f51a93ae9e4008de171bb2c960bf00837dfe07c2d295c007b23d5e521f546400000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110837,0x8b15061de9a5f18008b23efa4a459fd3008b2c61238ef40c20085b1b9b1886e99300871ac894ddcd51100873b3cd2781823a0079d80171bbe91a4007f209893539a7c2007f8b1489cb8911300952c307aed19ce6008f61a37f5797c7900934ed87737d2637008d78dabdce59cc500913a3d7db82b7d4008b3221f0323f9c3008dc6c060c1edc0500874fbd917de9ca70089490345dc9909a007fca087414be53d0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113393,0x85feccd2a68e3a700870c4a60f666183000000000000000000081818a74ab3ebe00081fe58a5b4477930000000000000000000756388df7f57208007b29975761c745a0091267c2f8efed39008b578b7a42d8435008f4048995328573008963d44ab8a84e5008d231757402e99b008714d65abe257bc00899bcdd7b5c5e490083259ed3f9188af0085457df27dfebd8007bd84f310a3cb640000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,115250,0x81d9b3c89fed9250000000000000000000000000000000000007d8984ec5732b2b000000000000000000000000000000000000716e9dc18976c68008d12952df061c8600873e140bae4d726008b25c65fe38806d008543c68fb5ecc9a00890660cef5801060081ed07c7e657a8700857000a903f79a1007df84aa6fa47a98008130c3a4eb911a6007763c36f82e3c420000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116522,0x87eff1d845542d800831de1207c9a1790087061907b9f145f00811f05c5862d8fc0083cbde5ca9008df007da97c02aab1014008138020831b59aa00798272f654e22d0007bddccacde5c670006db64802ba893ed0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1214814636749832864842043261304169863838358392572669986814561139

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N49
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
