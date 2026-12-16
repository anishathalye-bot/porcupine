package porcupine

// Annotation is the visualization annotation type LinearizationInfo stores.
// The visualizer itself is not part of this proof tree. This declaration is
// only here so the checker package typechecks. The repository's
// visualization.go is unchanged.
type Annotation struct {
	ClientId        int
	Tag             string
	Start           int64
	End             int64
	Description     string
	Details         string
	TextColor       string
	BackgroundColor string
	_               struct{}
}
